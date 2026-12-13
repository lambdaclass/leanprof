# Hunting a 6.84 GiB bug in Lean 4 (and profiling all 8,624 modules of Mathlib)

A few months ago we tried to speed up the tokenizer in [lean-compiler-backend](https://github.com/unbalancedparentheses/lean-compiler-backend), a QBE-compatible compiler backend written in Lean 4. The old version was a `for c in source` loop with seven `let mut` variables. Lean compiled that into a `WellFounded.opaqueFix₃` loop that allocated seven constructor cells per input byte: 4.07 million allocations just to tokenize 562 KB of zlib.

We rewrote it to pass loop state in function arguments and read bytes in place with `getUTF8Byte`. The new version was **30 times slower**.

Nothing in the Lean code looked suspicious. The loop was linear, it did less work than before, and the output matched byte for byte. The entire slowdown came from one line written above a chain of branches:

```lean
let flush := ... tokens.push ...
```

Because `tokens` was still live in the other branches, its reference count was 2 when `push` ran. Lean's runtime checks whether an array has a single owner before mutating it in place; when it does not, `lean_array_push` allocates a new buffer and copies every element first. On zlib's `crc32` alone, that single binding copied the token array **91,020 times**, moving **6.84 GiB** of memory. Moving the push inside the branches that actually flushed dropped copies to zero and cut whole-program allocations by 28% (11.9M down to 8.6M).

A normal sampling profiler (`perf`, `samply`, Instruments) shows you CPU time inside `lean_copy_expand_array`. If you demangle Lean's C symbols, you can see which function called it. What it will not tell you is how many times it copied, how many bytes it moved, whether the value was shared vs. multi-threaded vs. a compile-time constant, or which `lean_inc` in the generated C stole exclusivity.

We built [leanprof](https://github.com/lambdaclass/leanprof) to answer those questions directly, across runtime code, tactic proofs, and parallel Lake builds.

---

## How Perceus reference counting silently turns loops quadratic

Lean values are immutable in the surface language, and Perceus reference counting makes `Array.push`, `String.push`, and `ByteArray.push` amortized O(1) as long as the value is *exclusive* (reference count 1, never shared across threads). Break that invariant by accident and your O(n) loop becomes O(n²), with no warning from the compiler and no clue in the source syntax.

Here is the minimal shape (`Examples/CopyBug.lean`):

```lean
def buildWithHistory (n : Nat) : Array Nat × Array (Array Nat) := profile! "buildWithHistory" Id.run do
  let mut acc : Array Nat := Array.mkEmpty 0
  let mut history : Array (Array Nat) := #[]
  for i in [0:n] do
    history := history.push acc
    acc := acc.push i
  return (acc, history)
```

In the C that Lake writes to `.lake/build/ir/`, the loop body compiles to:

```c
lean_inc(v_fst_30_);
v___x_35_ = lean_array_push(v_snd_31_, v_fst_30_);
lean_inc(v_i_26_);
v___x_36_ = lean_array_push(v_fst_30_, v_i_26_);
```

`v_fst_30_` is `acc`. The `lean_inc` hands a second reference to `history` right before `acc.push i` runs, so iteration `i` copies `i` elements.

When you run `leanprof run` on any Lake executable, it recompiles the project's C with macro shims (`-Dlean_array_push=leanprof_array_push` and friends) and links a small C runtime. We learned the hard way not to do this in place: an earlier version swapped instrumented `.o` files inside `.lake/build` and restored the originals afterwards. Four rounds of code review each uncovered another way that could leave a dependency broken with `undefined symbol: leanprof_dec_ref_cold` (interrupted runs, `--no-deps`, Lake's artifact cache, cross-device renames). We ripped all of that out. Now `leanprof` builds exclusively inside `.lake/leanprof/build` and never touches your normal build directories.

For `copybug -- 2000`, `leanprof run` outputs:

```
     calls      total       self  %wall       mean        p50        p99  scope  (where)
         1     3.1 ms     3.1 ms  11.8%     3.1 ms     3.0 ms     3.0 ms  buildWithHistory  (Examples/CopyBug.lean:17)
         1   108.6 µs*   67.4 µs   0.4%   108.6 µs    98.3 µs    98.3 µs  report  (Examples/CopyBug.lean:35)
     10945    41.1 µs*   41.1 µs   0.2%      44 ns       0 ns     304 ns  fib  (Examples/CopyBug.lean:15)
         1    10.9 µs    10.9 µs   0.0%    10.9 µs    10.8 µs    10.8 µs  build  (Examples/CopyBug.lean:25)

copies of non-exclusive values (each one copied the whole value)
  copies       bytes       time  %scope  kind   why     in scope          function  (where)
    2001    15.3 MiB     3.1 ms   98.8%  Array  shared  buildWithHistory  buildWithHistory (in Std.Legacy.Range.forIn'.loop)  (Examples/CopyBug.lean:17)
```

Then `leanprof explain` reads the C in `.lake/build/ir/`, walks backwards from the copying `lean_array_push` to the `lean_inc` that bumped the refcount, and maps both back to Lean lines with the exact C lines as evidence:

```
$ leanprof explain
buildWithHistory (in Std.Legacy.Range.forIn'.loop)  Examples/CopyBug.lean:17
  Array copies: 1999 shared, 2 of a constant; 15.3 MiB, 3.10 ms copying
  why: `acc` is stored in `history` at line 21 (`history := history.push acc`) and is updated
       afterwards at line 22 (`acc := acc.push i`): both refer to the same Array, so the Array.push
       copies it.
  where: Examples/CopyBug.lean lines 21, 22
  evidence: .lake/build/ir/Examples/CopyBug.c:186 `v___x_36_ = lean_array_push(v_fst_30_, v_i_26_);`, second reference at .lake/build/ir/Examples/CopyBug.c:183
```

If the extra reference came from a caller rather than the same function, `leanprof explain --why EXE` wraps `lean_inc` at runtime to catch who took it.

---

## Seven real catches from pointing leanprof at Lean codebases

Once the runtime shims worked, we ran `leanprof` across real Lean projects without modifying a line of their code: our own compilers (`lean-compiler-backend` and `concrete`), `doc-gen4`, `verso`, `lean-regex`, `LeanProfiler`, and `Lake` itself. Nearly every single one turned up something unexpected.

### 1. A profiler that copied its own event log on every span

While benchmarking `leanprof` against [LeanProfiler](https://github.com/lean-dojo/LeanProfiler), we noticed LeanProfiler's per-span overhead started at 4.6 µs and climbed to **88.5 µs** as a run got longer. Running `leanprof run` on LeanProfiler itself showed why immediately: at 4,000 spans, `completeSpan` made **8,002 array copies (61.1 MiB)**.

LeanProfiler stores its event array inside a global `Std.Mutex`. In Lean's runtime, any object reachable from more than one thread is marked multi-threaded (`m_rc == 0`) and is *never* updated in place again, even when only one reference exists. Every span pushed onto that array copied every span recorded before it.

### 2. The copy fix that accidentally added 59,514 allocations

In `lean-compiler-backend`'s `CFG.build`, `leanprof explain` caught `successors.set! i (successors[i]!.push target)` copying inner arrays 121,054 times because `successors` still held element `i` during `push`. Replacing `set!` with `Array.modify` takes the element out first.

Our first patch updated `successors` and `predecessors` inside the same loop. When we checked it with `leanprof run --allocs`, copies dropped, and total allocations *went up* by 59,514, because the tuple carrying both arrays through the loop stopped hitting Lean's constructor reuse pass. Filling `predecessors` in a second pass eliminated both. In the same codebase, `Parser.peek` returned `Option String` through `StateT` over `Except` (three heap allocations per peek, 910,550 total); marking it `@[inline]` and adding `peekIs` dropped all 910k allocations to zero.

### 3. `doc-gen4`: one quadratic SQL join and SQLite's hidden memory mutex

Running `leanprof sample` and `leanprof run` on [doc-gen4](https://github.com/leanprover/doc-gen4) (generating API docs for Lean's `Std`: 50,979 constants, 494 modules) exposed three separate bottlenecks in one afternoon:

- **Pass 1 (`genCore`)**: 59% of the 68-second run went to `computeEquations?` realizing equation lemmas that the HTML renderer later drops if they are too big, and `DocGen4.Process.process` copied module member arrays 29,026 times (69.9 MiB) by reading `res[moduleName]!` before pushing.
- **Pass 2 (`fromDb`)**: **66% of CPU time** was a single SQL query (`getContainedNames`) doing a quadratic range self-join per module instead of sorting ranges once in Lean.
- **SQLite contention**: **12.7% of total CPU time** was 20 parallel rendering tasks stalling inside `sqlite3_mutex_enter` from `sqlite3Malloc` and `sqlite3_free`. Every task had its own database connection, so why were they fighting over a lock? Because SQLite tracks global memory statistics behind a mutex unless compiled with `-DSQLITE_DEFAULT_MEMSTATUS=0`, and `leansqlite` did not pass that flag.

### 4. `verso`: pretty-printing JSON inside a binary-search comparator

[Verso](https://github.com/leanprover/verso) is the documentation tool used for Lean's official manuals. Profiling its user guide build and render turned up three gems:

- **23% of total CPU time** was `Index.addEntry.cmpEntry`, 90% of it inside `Std.Format.pretty`. `Array.binInsert` compared index entries with the same id via `toString e1 < toString e2` — pretty-printing both JSON trees to strings on *every single comparison* of a binary search.
- At compile time, a **three-line function** (`renderTaggedInMeta`) cost **125.0 M heartbeats** (15% of four modules, all in codegen) because it called SubVerso's monad-polymorphic `renderTagged` with eight instance arguments, forcing the compiler to re-specialize and recompile the entire function for `ReaderT Context MetaM`.
- Static asset decoding (`Z85.decodeChunk`) returned four bytes as a nested tuple and built a `Substring` per 5-byte chunk: **1.23 million allocations** to decode 1.2 MB of embedded files.

### 5. `lean-regex`: 15 allocations per character and 13.7M indirect closure calls

Profiling [lean-regex](https://github.com/pandaman64/lean-regex) (a verified NFA / Pike VM regex engine) on 4.58 MB of Lean source found **204.9 million allocations (4.58 GiB)** across 13.7M input characters — **15 allocations per character**, with a third of total CPU in malloc/free — because the ε-closure work stack was a `List` instead of a reusable `Array` kept in the search state. `leanprof run --counters` also caught **13,702,767 indirect closure applications** (`lean_apply_3`), 100% of them from a single unspecialized `Strategy` parameter on `Regex.VM.εClosure`.

### 6. `concrete`: 979k string copies and 2.93M failed reuse checks

On [Concrete](https://github.com/lambdaclass/concrete) (our own systems programming language whose compiler is written in Lean 4), compiling a Lox interpreter plus its standard library triggered **979,199 string copies** and **2,933,669 failed constructor reuse checks** inside a single `filterMap` in `elabModule` that scanned every method signature of an imported module for every imported symbol, plus `9.2%` of CPU in `List.reverseAux` from `xs := xs ++ [x]` inside elaborator loops, and per-character `Option Char` heap allocations in `LexerState.advance`.

### 7. `Lake` itself: 19% faster no-op builds on Mathlib projects

Using `leanprof run --core --allocs` (which rewrites symbols in copies of Lean's precompiled `Init`/`Std`/`Lean` libraries with `objcopy`), we profiled a no-op `lake build` on a 3,709-module Mathlib project:

- Lake's build job queue did **3,700 array copies (5.4 MiB)** between monitor drains.
- `Lake.Package.findModule?` made **758,544 allocations** (22% of all Lake allocations) because `self.leanLibs` allocated a fresh array of `ConfigTarget`s on every import lookup.
- Up-to-date modules were `stat`ed 35 times each (131,215 `stat` calls total).

Four small patches (caching the first existence check, scanning `targetDecls` directly, switching the job queue to a list, and using `posix_spawnp`) cut the no-op build by **19%** (1.58 s to 1.29 s median across 20 interleaved runs). All seven candidate patches are in [docs/upstream/lean4/](https://github.com/lambdaclass/leanprof/tree/main/docs/upstream/lean4).

---

## Compile time: iterators in RBTrees and all 8,624 modules of Mathlib

Slow Lean compilation is a different problem. `set_option trace.profiler true` prints wall-clock times for one file at a time, and wall clock swings by 15–50% whenever other cores are busy.

Lean also tracks **heartbeats**, an internal deterministic counter of elaboration work. Across two runs of all 195 modules of Batteries (~1.5 billion heartbeats), `leanprof elab --project --heartbeats` differed by 3,394 heartbeats total — about **2 parts in a million**. That is reproducible enough to diff on every pull request.

`leanprof elab` drives modules in parallel through an in-process driver, capturing per-declaration phase breakdowns (elaboration, kernel, compiler, linters), exact `line:col` spans for terms and tactics, repeated work across files, and a table attributing `isDefEq` unfolds, `whnf`, `simp`, and `Meta.synthInstance` back to the *definition* that caused the work.

### Batteries: why are iterators showing up inside `RBTree`?

Profiling all 195 modules of Batteries `v4.35.0` took 17 seconds on 18 cores (vs. 13.3 s for a clean `lake build`). Two findings jumped out:

- `decreasing_tactic` (14.4%) and `get_elem_tactic` (9.7%) consumed nearly a quarter of the entire library's heartbeats.
- `Std.Iterator.IsPlausibleStep` (`Init/Data/Iterators/Basic.lean:375`) was unfolded **24,369 times** across 69 declarations (2.3 s of `isDefEq` work). Most of it happened inside `RBTree` proofs (`Recycling/RBTree/WF.lean`, `Lemmas.lean`) that never mention iterators at all: termination proofs were unifying straight through the iterator library's step relation.

You never spot that from a single-file trace; it only becomes obvious when unfolds are summed per definition across the whole library.

### Profiling every module in Mathlib v4.35.0

We ran `leanprof elab --heartbeats` across all **8,624 modules** of Mathlib `v4.35.0` (commit `56a005855e`):

- **261.55 G heartbeats** (82.5% elaboration, 11.4% linters, 4.18% kernel, 1.93% compiler)
- **532,932 declarations** with cost
- **2,262,367 exact term/tactic ranges**

To make that browsable without downloading a 200 MB HTML file, `leanprof html --site` writes a slim index plus one `.json.gz` chunk per module, decompressed on demand in the browser via `DecompressionStream`. It is live here (press `/` to jump to any of the 8,624 files):

https://lambdaclass.github.io/leanprof/docs/profiles/mathlib-v4.35.0-all/index.html

![Mathlib v4.35.0 Explorer showing 262 GHB across 8,624 modules](../images/mathlib-explorer.png)

Inspecting the 20 slowest files turned up two immediate patches (neither changes the elaborated terms):

1. **`AlgebraicGeometry/EllipticCurve/Projective/Formula.lean` (−55.3% heartbeats, 8.2 s → 2.6 s).**
   Two plain polynomial *definitions* (`negDblY` and `dblX`, not even proofs) cost ~150 M heartbeats each. Turning down the threshold showed `instHPow` being retried **11,309 times** for ~60 powers. Unannotated numeral exponents (`^ 2`, `^ 3`) wait on default instances, and while they sit pending every round retries all of them. Writing `^ (2 : ℕ)` in eight definitions cut the file from 441.0 M to 197.0 M heartbeats.

2. **`Analysis/Fourier/FourierTransform.lean` (−68.8% heartbeats, 10 s → 3.5 s) and `LpSpace.lean` (−46.3%, 3.6 s → 2.1 s).**
   Eight one-line `rfl` lemmas were burning 37–63 M heartbeats each. The definitions table pointed straight at `MeasureTheory.AEEqFun` (360 M across those 8 lemmas), and repeated work showed `↥(Lp E 1 ?m) =?= ↥(Lp E 1 volume)` running 68 times (131 M). In `(f : Lp (α := V) E 1)`, the measure is a `by volume_tac` auto-parameter that fires only at the end of the signature, so every coercion before that tries to unify a metavariable against `volume` by unfolding the `Lp` quotient. Passing `(volume : Measure V)` explicitly dropped `FourierTransform.lean` from 526.4 M to 164.3 M heartbeats.

Both patches are in [docs/upstream/mathlib/](https://github.com/lambdaclass/leanprof/tree/main/docs/upstream/mathlib). Across those 20 slowest files, 252 declarations wrapped in `set_option backward.isDefEq.respectTransparency false in` also accounted for **25.6%** of total heartbeats (2.34 G out of 9.15 G), including 560 M of `Modules/Tilde.lean`'s 879 M.

---

## Exact CI gating (and refusing fake proof "speedups")

Benchmarking wall time on shared GitHub Actions runners produces mostly noise. Shared copies, allocation counts, call counts, and heartbeats do not depend on noisy neighbors.

In unit tests, you can assert zero copies directly:

```lean
let r ← (expectNoCopies (pure (linear 100)) |>.toBaseIO)
```

In CI, `leanprof compare base.json new.json` fails if shared copies grow at any site, total allocations increase, a scope's call count changes, or a declaration's heartbeats rise by more than 1% and 1,000. Our GitHub Action (`lambdaclass/leanprof@main`) runs base and head on the same runner and comments the diff on the PR.

One Lean-specific detail we added for `leanprof experiment` (and AI agents calling `leanprof mcp`): in Lean, the cheapest fake optimization is deleting a proof obligation, introducing a `sorry`, or adding an axiom. Before `leanprof experiment` even looks at speed, it runs a **proof-preservation audit** that refuses any candidate that changes theorem statements, adds axioms, or drops tests.

For multi-core builds that OOM in CI, `leanprof build-memory` tracks real peak RSS per `lean` process, build critical path, slack, and DAG-aware safe `-j` limits for a given RAM budget. Any JSON report can be viewed locally with `leanprof html`, in VS Code, or by dragging and dropping it into the 100% client-side viewer at https://lambdaclass.github.io/leanprof/viewer/.

---

## How leanprof compares to other Lean 4 tools

Most Lean 4 performance tools focus on a single slice of the stack. We benchmarked `leanprof` directly against them ([full results](https://github.com/lambdaclass/leanprof/blob/main/bench/RESULTS.md), [compile-time head-to-head](https://github.com/lambdaclass/leanprof/blob/main/docs/case-studies/compile-time-vs-lean-source-profiler.md)):

| Tool | What it focuses on | Measured difference with `leanprof` |
|---|---|---|
| **[LeanProfiler](https://github.com/lean-dojo/LeanProfiler)** | Manual runtime spans + Perfetto traces | Requires editing project code and pays 4.6 µs per span at first, rising to 88.5 µs as its `Std.Mutex` event array copies. `leanprof` probes cost 5–8 ns on Apple Silicon (23 ns on Linux), work without touching project source (`--auto`), and report shared copies, allocations, and IR causes. |
| **[lean-source-profiler](https://github.com/Vilin97/lean-source-profiler)** | Exact source-range compile profiling | Sequential whole-project runs took 103–152 s on Batteries vs. 17 s in parallel with `leanprof elab --project`; detailed mode is 1.3–1.9× slower per file and records wall time only (no deterministic `--heartbeats`, cross-file repeated work, or CI diffing). Its compact mode is slightly lighter on files with many tiny `match` expressions (`RBTree/WF.lean`), where `leanprof` keeps `trace.profiler` on to separate kernel/compiler/linter cost. |
| **[LeanBench](https://github.com/alok/LeanBench)** | In-Lean benchmark suites | Requires benchmark code inside the project. On paired regression tests, `leanprof measure-pair` caught 2% slowdowns 5/5 times with 0/120 false positives, vs. 0/5 and 21/120 false positives for LeanBench at a 5% threshold. `leanprof` also imports/exports LeanBench JSON. |
| **[lakeprof](https://github.com/Kha/lakeprof)** | Lake build critical paths | `leanprof build-memory` covers critical paths, per-module slack, rebuild impact, `-j` scaling, and Perfetto/DOT exports, and adds per-module peak RSS, DAG-aware safe `-j` limits for a RAM cap, and a Gantt timeline. |
| **[FlameTC](https://github.com/hargoniX/Flame) & [rust-leanwake](https://github.com/conao3/rust-leanwake)** | Type-class flame graphs / slowest proofs | Built into `leanprof elab` (hierarchical `Meta.synthInstance` flame graphs with backtracking failure ratios, `--two-pass` ranking, chronological timelines, and `--firefox` export). |
| **[samply](https://github.com/mstange/samply) / `perf` / [radar](https://github.com/leanprover/radar)** | Native CPU sampling / CI tracking | `leanprof sample` wraps `samply`, demangles Lean names back to `file:line`, reconstructs deep-recursion stacks that Linux `perf` truncates (1.2 pp error vs. samply's 14.8 pp), and exports `radar`-compatible JSONL (`export-radar`). |

None of the other tools inspect Lean's reference-counting layer: non-exclusive array/string copies, failed constructor reuse, IR root-cause tracing, or retained heap walks (`run --retained`).

---

## What leanprof still gets wrong or cannot see

- **No line numbers in Lean's C output.** Lean emits C without `#line` directives. Runtime copies and allocations are attributed per declaration; `explain` recovers Lean lines by matching the generated C against source text and prints its confidence level.
- **Probe bias on nanosecond leaf functions.** Instrumented timing (`profile!`, `run --auto`) subtracts calibrated probe overhead (0.98–1.06× of uninstrumented totals on real workloads), but still over-reports 1 ns functions by 3–5×. Use `leanprof sample` for CPU share on tiny hot functions.
- **Allocations inside `libleanrt`.** Allocations made inside Lean's own C++ runtime rather than compiled Lean code are invisible from outside. Fixing both this and exact line info cleanly requires small upstream hooks in Lean; we wrote up a concrete proposal in [docs/proposals/runtime-profiling-hooks.md](https://github.com/lambdaclass/leanprof/blob/main/docs/proposals/runtime-profiling-hooks.md).
- **Platforms.** Tested on macOS arm64/x86-64 and Linux x86-64/arm64 (Lean 4.34+). On Windows, use WSL 2 for now.

---

## Try it

Prebuilt binaries are on GitHub Releases (`v0.2.1`), or `install.sh --source` builds from scratch:

```sh
curl -sSfL https://raw.githubusercontent.com/lambdaclass/leanprof/main/scripts/install.sh | sh

cd your-lean-project
leanprof run yourapp -- your-args
leanprof explain
leanprof elab --project --heartbeats
leanprof html
```

- Repository: https://github.com/lambdaclass/leanprof
- Docs & benchmarks: https://lambdaclass.github.io/leanprof/
- Live Mathlib v4.35.0 explorer (8,624 modules): https://lambdaclass.github.io/leanprof/docs/profiles/mathlib-v4.35.0-all/index.html
- Client-side JSON report viewer: https://lambdaclass.github.io/leanprof/viewer/
