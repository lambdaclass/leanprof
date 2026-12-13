# Profiling Lean 4 programs and proofs with leanprof

*Draft for the LambdaClass blog.*

A few months ago we rewrote the tokenizer in a QBE-compatible compiler backend written in Lean 4 ([lean-compiler-backend](https://github.com/unbalancedparentheses/lean-compiler-backend)). The original version used a `for c in source` loop with seven `let mut` variables. Lean compiled that into a `WellFounded.opaqueFix₃` loop allocating seven constructor cells per byte: 4.07 million allocations to tokenize 562 KB of zlib input.

We rewrote it to keep the state in function arguments and read bytes directly with `getUTF8Byte`. The new version was 30 times slower.

Nothing in the source code looked wrong. The loop was linear, it did not do extra work, and the output matched byte for byte. The problem was a single binding:

```lean
let flush := ... tokens.push ...
```

written above a chain of branches. Because `tokens` was still reachable in the other branches, its reference count was 2 when `push` ran. Lean's runtime checks whether an array is exclusive before updating it in place; when it is not, `lean_array_push` copies the whole array first. On zlib's `crc32` alone, that one binding caused 91,020 full copies of the token array, moving 6.84 GiB of memory. Moving `push` inside the branches that actually flushed dropped copies to zero and cut whole-program allocations by 28% (11.9M down to 8.6M).

Standard sampling profilers (`perf`, `samply`, Instruments) show you time inside `lean_copy_expand_array`, and if you demangle the symbols you can usually tell which function called it. They cannot tell you how many times it copied, how many bytes it moved, whether the array was shared vs. multi-threaded vs. a compile-time constant, or which `lean_inc` in the generated C stole exclusivity.

We built [leanprof](https://github.com/lambdaclass/leanprof) because we kept hitting variations of this problem across runtime code, tactic proofs, and Lake builds.

---

## Silent copies and how leanprof finds them

Lean values are immutable in the surface language, and Perceus reference counting makes updates to `Array`, `String`, and `ByteArray` amortized O(1) as long as the value has a single owner on a single thread. When that invariant breaks, a linear loop turns quadratic with no compiler warning and no obvious sign in the source.

Take a small synthetic version (`Examples/CopyBug.lean`):

```lean
def buildWithHistory (n : Nat) : Array Nat × Array (Array Nat) := profile! "buildWithHistory" Id.run do
  let mut acc : Array Nat := Array.mkEmpty 0
  let mut history : Array (Array Nat) := #[]
  for i in [0:n] do
    history := history.push acc
    acc := acc.push i
  return (acc, history)
```

In the C that Lake writes to `.lake/build/ir/`, the loop body looks like this:

```c
lean_inc(v_fst_30_);
v___x_35_ = lean_array_push(v_snd_31_, v_fst_30_);
lean_inc(v_i_26_);
v___x_36_ = lean_array_push(v_fst_30_, v_i_26_);
```

`v_fst_30_` is `acc`. The `lean_inc` gives `history` a reference before `acc` is pushed to, so every iteration copies an array of length `i`.

Running `leanprof run` on a Lake target compiles the project's C into an isolated directory (`.lake/leanprof/build`) with macro shims such as `-Dlean_array_push=leanprof_array_push` and links a small C runtime. We used to swap object files inside `.lake/build` and restore them afterwards, which turned out to be brittle (interrupted runs, `--no-deps` dependencies, Lake's cache, cross-device renames). Keeping instrumented artifacts in a separate tree avoids touching the project's normal build at all.

For `copybug -- 2000`, `leanprof run` prints:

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

`leanprof explain` then inspects the C in `.lake/build/ir/` for each copy site, traces back from the `lean_array_push` call to the `lean_inc` that bumped the refcount, and reports the matching Lean lines along with the C line numbers:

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

Static IR inspection only works inside a single function. When the extra reference was taken in a caller, `leanprof explain --why EXE` rebuilds with `lean_inc` wrapped and records at runtime where copied objects last had their refcount incremented.

A few real bugs we found this way:

- **Updating an element inside an outer array.** In `lean-compiler-backend`'s `CFG.build`, `successors.set! i (successors[i]!.push target)` copied the inner array 121,054 times because `successors` still held a reference to element `i` during `push`. Switching to `Array.modify` takes the element out first. Our first version of that fix updated `successors` and `predecessors` in the same loop, and `leanprof run --allocs` showed that it *added* 59,514 allocations because the tuple carrying both arrays stopped being reused. Filling `predecessors` in a second pass got rid of both.
- **Monad-stack allocations in hot helpers.** `Parser.peek` in the same compiler returned `Option String` inside `StateT` over `Except`: three allocations per call (the `Option`, the state pair, `Except.ok`), 910,550 allocations total. Marking it `@[inline]` and adding `peekIs` / `peekStartsWith` for literal checks dropped those to zero.
- **Arrays inside `Std.Mutex`.** Lean marks any object reachable from more than one thread as multi-threaded (`m_rc == 0` in the header) and never mutates it in place again, even if nobody else currently holds a pointer to it. While benchmarking [LeanProfiler](https://github.com/lean-dojo/LeanProfiler), `leanprof run` flagged 8,002 array copies (61.1 MiB) in `completeSpan` at 4,000 spans because its event array lives inside a global `Std.Mutex`. Every span copied the whole log.
- **Lake itself.** Running `leanprof run --core --allocs` (which rewrites symbols in copies of Lean's precompiled `Init`/`Std`/`Lean` libraries using `objcopy`) on a no-op `lake build` of a 3,709-module Mathlib project turned up 3,700 array copies (5.4 MiB) in Lake's job queue and 758,544 allocations in `Lake.Package.findModule?` (building a fresh `leanLibs` array on every import lookup). Combined with avoiding redundant `stat` calls and using `posix_spawnp`, four small patches cut the no-op build wall time by 19% (1.58 s to 1.29 s median).

When you just want CPU time with zero instrumentation overhead, `leanprof sample` drives `samply` underneath and maps symbols back to Lean declarations. We keep both modes because instrumentation is exact for counts (calls, copies, allocations, reuse failures, closure applications, freeing pauses) but adds ~10 ns per probe, which distorts tiny 1 ns functions. Sampling gives unbiased CPU share without counts.

---

## Compile time: heartbeats, Batteries, and all 8,624 modules of Mathlib

Slow Lean builds have a different flavor of frustration. `set_option trace.profiler true` dumps a wall of wall-clock timings for one file at a time, and wall clock moves around by 10-20% whenever other cores are busy.

Lean also tracks **heartbeats**, an internal deterministic counter of elaboration work. Across two full runs of Batteries (195 modules, ~1.5 billion heartbeats), `leanprof elab --project --heartbeats` differed by 3,394 heartbeats total (about 2 parts in a million). That makes compile-time profiling reproducible enough to diff and gate in CI.

`leanprof elab` runs modules in parallel through an in-process driver that records:

1. Per-declaration cost split into elaboration, kernel checking, code generation, and linters.
2. Exact `line:col` spans for individual terms and tactics.
3. Repeated operations across the project (normalized up to metavariable numbers).
4. Attribution of `isDefEq` unfolds, `whnf` reductions, `simp` lemmas, and `Meta.synthInstance` attempts back to the *definition* that triggered them, with its file and line.

### Batteries: iterators leaking into RBTree proofs

Profiling all 195 modules of Batteries `v4.35.0` took 17 seconds on 18 cores (compared to 13.3 s for a clean `lake build`). Two numbers stood out immediately:

- `decreasing_tactic` (14.4%) and `get_elem_tactic` (9.7%) together accounted for nearly a quarter of the entire library's elaboration heartbeats.
- In the "definitions behind the work" table, `Std.Iterator.IsPlausibleStep` (`Init/Data/Iterators/Basic.lean:375`) was unfolded **24,369 times** across 69 declarations (2.3 seconds of `isDefEq` work). Most of the cost came from `RBTree` proofs (`Recycling/RBTree/WF.lean`, `Lemmas.lean`) that never mention iterators at all. Those are the same declarations spending hundreds of milliseconds in `decreasing_tactic`, so termination proofs were unifying through the iterator step relation.

You do not see that from a per-line trace of one file; it only jumps out when unfolds are summed by definition across the whole package.

### Mathlib v4.35.0: all 8,624 modules

We ran `leanprof elab --heartbeats` across all **8,624 modules** of Mathlib `v4.35.0` (commit `56a005855e`):

- **261.55 G heartbeats** total (82.5% elaboration, 11.4% linters, 4.18% kernel, 1.93% compiler)
- **532,932 declarations** with cost
- **2,262,367 exact term/tactic source ranges**

We turned the output into a static site (`leanprof html --site`) where the index holds the project summary and each module is stored as an individual `.json.gz` chunk decompressed on demand in the browser via `DecompressionStream`. It is browsable live here:

https://lambdaclass.github.io/leanprof/docs/profiles/mathlib-v4.35.0-all/index.html

(Press `/` on the page to jump straight to any of the 8,624 modules.)

Looking at the top 20 slowest files produced two straightforward patches immediately, both changing only syntax without altering the elaborated terms:

1. **`AlgebraicGeometry/EllipticCurve/Projective/Formula.lean` (−55.3% heartbeats, 8.2 s → 2.6 s).**
   Two plain polynomial *definitions* (`negDblY` and `dblX`) were among the most expensive declarations in Mathlib (~150 M heartbeats each). With `trace.profiler.threshold 0`, `instHPow` was being tried 11,309 times for about 60 powers. Unannotated numeral exponents (`^ 2`, `^ 3`) wait on default instances, and while they stay pending, each round retries all of them. Writing `^ (2 : ℕ)` in the eight definitions dropped the file from 441.0 M to 197.0 M heartbeats.

2. **`Analysis/Fourier/FourierTransform.lean` (−68.8% heartbeats, 10 s → 3.5 s) and `LpSpace.lean` (−46.3%, 3.6 s → 2.1 s).**
   Eight one-line `rfl` lemmas were costing 37–63 M heartbeats each. The definitions table pointed straight at `MeasureTheory.AEEqFun` (360 M across those 8 lemmas), and the repeated-work table showed `↥(Lp E 1 ?m) =?= ↥(Lp E 1 volume)` running 68 times (131 M). In `(f : Lp (α := V) E 1)`, the measure is an auto-parameter (`by volume_tac`) that does not fire until the end of the signature, so every coercion along the way tries to unify a metavariable against `volume` by unfolding the `Lp` quotient. Writing `Lp E 1 (volume : Measure V)` explicitly cut `FourierTransform.lean` from 526.4 M to 164.3 M heartbeats.

Both patches are in [docs/upstream/mathlib/](https://github.com/lambdaclass/leanprof/tree/main/docs/upstream/mathlib).

We also noticed that across those 20 slowest files, 252 declarations wrapped in `set_option backward.isDefEq.respectTransparency false in` accounted for 25.6% of total heartbeats (2.34 G out of 9.15 G), including 560 M of `Modules/Tilde.lean`'s 879 M.

---

## Exact regression checks instead of noisy CI timings

Benchmarking wall time on shared GitHub Actions runners is mostly an exercise in ignoring false alarms. Copies of shared values, allocation counts, call counts, and elaboration heartbeats do not depend on noisy neighbors.

For unit tests, leanprof exposes assertions you can run in a test binary compiled with its flags:

```lean
let r ← (expectNoCopies (pure (linear 100)) |>.toBaseIO)
```

For pull requests, `leanprof compare base.json new.json` fails if shared copies increase at any site, total allocations go up, a scope's call count changes, or a declaration's heartbeats grow by more than 1% and 1,000. There is a GitHub Action (`lambdaclass/leanprof@main`) that profiles base and head on the same runner and posts the diff as a PR comment, and a separate `leanprof build-memory` command that measures actual parallel `lake build` peak RSS, critical path, and safe `-j` limits for a given RAM budget.

Every command outputs JSON that you can render into a self-contained HTML report (`leanprof html`), inspect in VS Code, query from an agent over MCP (`leanprof mcp`), or drag and drop directly into the client-side browser viewer at https://lambdaclass.github.io/leanprof/viewer/ (nothing leaves your machine).

---

## How leanprof compares to other Lean 4 tools

Most Lean 4 performance tools focus on a single part of the stack, and we benchmarked `leanprof` directly against them ([full results](https://github.com/lambdaclass/leanprof/blob/main/bench/RESULTS.md), [compile-time head-to-head](https://github.com/lambdaclass/leanprof/blob/main/docs/case-studies/compile-time-vs-lean-source-profiler.md)):

| Tool | What it focuses on | Measured difference with `leanprof` |
|---|---|---|
| **[LeanProfiler](https://github.com/lean-dojo/LeanProfiler)** | Manual runtime spans + Perfetto traces | Requires editing project code and pays 4.6 µs per span at first, rising to 88.5 µs as its `Std.Mutex` event array copies. `leanprof` probes cost 5–8 ns on Apple Silicon (23 ns on Linux), work without touching project source (`--auto`), and report shared copies, allocations, and IR causes. |
| **[lean-source-profiler](https://github.com/Vilin97/lean-source-profiler)** | Exact source-range compile profiling | Sequential whole-project runs took 103–152 s on Batteries vs. 17 s in parallel with `leanprof elab --project`; detailed mode is 1.3–1.9× slower per file and records wall time only (no deterministic `--heartbeats`, cross-file repeated work, or CI diffing). Its compact mode is slightly lighter on files with many tiny `match` expressions (`RBTree/WF.lean`), where `leanprof` keeps `trace.profiler` on to separate kernel/compiler/linter cost. |
| **[LeanBench](https://github.com/alok/LeanBench)** | In-Lean benchmark suites | Requires benchmark code inside the project. On paired regression tests, `leanprof measure-pair` caught 2% slowdowns 5/5 times with 0/120 false positives, vs. 0/5 and 21/120 false positives for LeanBench at a 5% threshold. `leanprof` also imports/exports LeanBench JSON. |
| **[lakeprof](https://github.com/Kha/lakeprof)** | Lake build critical paths | `leanprof build-memory` covers critical paths, per-module slack, rebuild impact, `-j` scaling, and Perfetto/DOT exports, and adds per-module peak RSS, DAG-aware safe `-j` limits for a RAM cap, and a Gantt timeline. |
| **[FlameTC](https://github.com/hargoniX/Flame) & [rust-leanwake](https://github.com/conao3/rust-leanwake)** | Type-class flame graphs / slowest proofs | Built into `leanprof elab` (hierarchical `Meta.synthInstance` flame graphs with backtracking failure ratios, `--two-pass` ranking, chronological timelines, and `--firefox` export). |
| **[samply](https://github.com/mstange/samply) / `perf` / [radar](https://github.com/leanprover/radar)** | Native CPU sampling / CI tracking | `leanprof sample` wraps `samply`, demangles Lean names back to `file:line`, reconstructs deep-recursion stacks that Linux `perf` truncates (1.2 pp error vs. samply's 14.8 pp), and exports `radar`-compatible JSONL (`export-radar`). |

The biggest gap across the rest of the ecosystem is runtime memory behavior specific to Lean's reference-counting compiler: counting non-exclusive array/string copies, tracking failed constructor reuse, reading `.lake/build/ir/` to explain which binding took the extra reference, and walking live heap graphs (`run --retained`). None of the other tools inspect that layer.

---

## What leanprof still gets wrong or cannot see

A few real limitations to keep in mind before trying it:

- **No line numbers in Lean's C output.** Lean emits C without `#line` directives. `leanprof` reports runtime copies and allocations per declaration; `explain` recovers Lean line numbers by matching the generated C against the declaration's source text and prints its confidence level when it does.
- **Probe overhead on tiny functions.** Instrumented timing (`profile!`, `run --auto`) subtracts calibrated probe overhead, which works well for real functions (0.98–1.06× of uninstrumented totals in our benchmarks), but still over-reports 1 ns functions by 3–5×. Use `leanprof sample` for CPU time on hot leaf functions.
- **Runtime internals.** Allocations made inside `libleanrt` itself (rather than compiled Lean code) are invisible from outside. Properly solving both this and exact source positions requires small hooks in Lean itself; we wrote up a concrete proposal in [docs/proposals/runtime-profiling-hooks.md](https://github.com/lambdaclass/leanprof/blob/main/docs/proposals/runtime-profiling-hooks.md).
- **Platforms.** Tested on macOS arm64/x86-64 and Linux x86-64/arm64 (Lean 4.34+). On Windows, use WSL 2 for now.

---

## Trying it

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
