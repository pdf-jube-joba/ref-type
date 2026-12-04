# Checked package and editing units

The implementation starts at published checker main `1e7d958d2c199307cb9850bcf1f39b17042cd973`. Package builds and module editing sessions both call `PackageChecker::check_reachable`. The resolver may demand source outside the initial syntactic dependency estimate. The checker runs every step newly emitted by resolution, including enclosing parameters and declarations demanded through imports and macro expansion.

## Trust boundary

A package build checks each dependency against its declared transitive manifest closure and saves a complete package record after all of its source modules pass. Independent workspace members can start from separate checker states. A focused check has its own lookup keys and can import a verified external package. It saves a typed dependency closure and checks the requested proof in the resulting environment. A later request can extend a smaller compatible closure. Configured build checkpoints use verified module boundaries.

The loader uses the `typed-units-v1` directory. It looks up a logical package instance or an editing scope and separately validates the saved input fingerprint. The fingerprint covers the checker build and settings, package instances, manifests, visible module headers, the ordered syntax of verified bodies, source locations, and the target inputs for recorded source dependency edges. Complete external inputs also contribute their transitive build keys. Macro definitions and captured bindings participate through their defining scopes. Changes to a visible header or source range can cause conservative misses.

The resolver object holds source and binding identities and the environment object holds checked declarations and the kernel expression graph. Content digests protect both objects. Semantic references identify source allocation sites, named members, structural terms, and specialized environments. Local wire indices and member-table slots reconstruct the graph. The importer stages both objects and reattaches deferred source bodies from the current immutable snapshot. Its checked-step ledger must cover the entire emitted unit. A failed import leaves the live checker untouched. Neither package nor module lookup consults earlier cache directories.

## Reproduction

Build release CLIs in isolated worktrees of published main and this branch. Use Python 3 and Linux to run the paired workload. The project directory must be dedicated to this fixture. The results directory must be new.

```sh
python benchmarks/cache/typed_units/compare.py BASELINE_CLI CANDIDATE_CLI PROJECT RESULTS
```

The generator writes 4,096 declarations each in A and B. Both arms use the same project directory, build the base package and seed the focused `app.C` check. Each of five trials starts from a copy of the corresponding seed and applies the two supplied binder edits. The harness checks the same six verified modules and compares stdout for each edit. It retains every CLI report and output alongside the CSV. Limits are 4 GiB virtual address space, 75 seconds in the checker, and 95 seconds in the outer harness.

The official-source cases use a disposable checkout of libs main `8606c3c99e709a27ef60b1b6de4abfe0db60ca7e`. In `std.Data.List.Mapping.Composition.Prop`, rename the induction hypothesis `ih` and its use to `inductionHypothesis`. In `category.Natural.Whiskering.Context.Laws`, rename the bound `u` and its use in the first proof of `precomposeIdentity` to `v`. For each case seed unedited source, run the edited source on the same cache, then run identical edited source on an empty cache.

```sh
CLI LIBS/libs/PACKAGE --module QUALIFIED_MODULE --module-only \
  --cache-dir CACHE --report-json REPORT --no-progress --diagnostics compact
```

## Scope

The unit of reuse is a completed dependency closure. Overlapping independent closures can require fresh checking when neither is a usable subset. A focused check still checks the requested leaf. The standalone multi-root `.ref` editor retains its in-process recovery and incremental checking. Its former disk verdict and runtime checkpoint readers have been removed. Measurements cover the two selected official proofs and the synthetic stress case.

## Measurements

Both release binaries were built locally with the locked workspace dependencies. The implementation under test is `315c2b6909fdf6a49fd903e216b9243353b4ccc9`. Each stress-test edit verified `base`, `base.Prim`, `app`, `app.A`, `app.B`, and `app.C`. The unrelated `app.Spare` stayed outside the request. Both arms produced identical inferred types on every paired edit.

| 4,096-declaration A/B case | CLI wall s | Worker s | Peak worker KiB | Fresh steps | Fresh / restored modules | Environment read / write B | Result read / write B | Cache B |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Published main, app seed | 14.284 | 12.031 | 518,544 | 8,203 | 4 / 0 | 1,668 / 3,268,762 | 249 / 980,286 | 4,259,865 |
| Checked units, app seed | 12.470 | 12.112 | 548,584 | 8,203 | 4 / 2 | 2,278 / 3,443,617 | 0 / 0 | 3,447,268 |
| Published main, edited median | 8.974 | 8.628 | 573,822 | 8,203 | 4 / 0 | 1,668 / 613,952.5 | 980,309 / 229 | 5,220,484.5 |
| Checked units, edited median | 2.620 | 2.184 | 479,524 | 4 | 1 / 5 | 3,445,895 / 0 | 0 / 0 | 3,447,268 |

The candidate was faster on all ten edits. The median paired saving was 6.407 seconds, ranging from 5.652 to 6.702 seconds. Median worker CPU was 8.518 seconds on main and 2.032 seconds on the candidate. Main reported one external environment hit while reporting zero restored modules. The candidate imported the complete base environment and the transient app dependency environment, then checked only `app.C`. The two seeds include a previously built base package.

A preliminary candidate used the same typed graph with a full table of owned references in its editing artifact. It read 6,298,722 environment bytes on this workload. Omitting the owned catalog entries from transient imports reduced that to 3,445,895 bytes. Dependency references remain in the artifact. The complete package format can supply a catalog to consumers. Individual paired runs, including base builds, are in [matched.csv](matched.csv).

| Official scope | Run | CLI wall s | Worker s | Peak worker KiB | Fresh steps | Fresh / restored modules | Environment read / write B | Cache B |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| std | Seed | 0.302 | 0.194 | 80,928 | 188 | 22 / 0 | 0 / 143,380 | 145,296 |
| std | Edited, warm | 0.849 | 0.237 | 78,576 | 3 | 1 / 21 | 143,380 / 0 | 145,296 |
| std | Edited, cold | 0.283 | 0.186 | 80,928 | 188 | 22 / 0 | 0 / 143,380 | 145,296 |
| category | Seed | 0.604 | 0.488 | 119,720 | 88 | 11 / 0 | 0 / 261,521 | 262,644 |
| category | Edited, warm | 0.319 | 0.217 | 103,136 | 5 | 1 / 10 | 261,521 / 0 | 262,644 |
| category | Edited, cold | 0.562 | 0.462 | 119,660 | 88 | 11 / 0 | 0 / 261,521 | 262,644 |

Each real arm ran once. Edited warm and edited cold agreed on acceptance, stdout, and verified paths. The std run took longer warm despite checking 185 fewer source steps. The category run reduced both elapsed time and fresh checking. A separate test left the std leaf untouched and changed the outer `Mapping(A, B: \Set)` parameter sort to `\Prop`. Warm and empty caches both rejected the proof with identical diagnostics, 187 source steps, and zero environment hits. [official.csv](official.csv)

## Validation and remaining work

The Rust tests cover expanding an editing request, consuming a subset of a fully built dependency, distinct outer captures with the same inner actual, interleaved declarations, changed macro bodies, changed captured definitions, replaced dependency receipts, and missing or truncated objects. They compare checked declarations and diagnostics against fresh runs. Process-level tests check deterministic typed objects and interrupted build recovery. The ordinary CLI language suite passed all 414 documented cases.

The full Rust run passed 382 tests and failed nine. Eight standalone source-file tests depend on the removed persistent result or runtime checkpoint paths. One workspace test expects an independent sibling to stay reusable after a semantic change inside a shared package closure. The next implementation gate is composing independently verified sibling closures in one package checker while preserving scope and source diagnostics. A separate gate is restoring standalone multi-root files through stable typed units while preserving editor recovery. Full-library builds and C07 were outside the measured workload.
