# Checked package and editing units

This report describes the checked-unit implementation released in v0.1.4. Its starting point was checker main `1e7d958d2c199307cb9850bcf1f39b17042cd973`. Package builds and module editing sessions both call `PackageChecker::check_reachable`. The resolver may demand source outside the initial syntactic dependency estimate. The checker runs every step newly emitted by resolution, including enclosing parameters and declarations demanded through imports and macro expansion.

## Trust boundary

A package build checks each dependency against its declared transitive manifest closure and saves a complete package record after all of its source modules pass. Independent workspace members can start from separate checker states. A focused check has its own lookup keys and can import a verified external package. It saves a typed dependency closure and checks the requested proof in the resulting environment. A later request can extend a smaller compatible closure. Configured build checkpoints use verified module boundaries.

The loader uses the `typed-units-v1` directory. It looks up a logical package instance or an editing scope and separately validates the saved input fingerprint. The fingerprint covers the checker build and settings, package instances, manifests, visible module headers, the ordered syntax of verified bodies, source locations, and the target inputs for recorded source dependency edges. Complete external inputs also contribute their transitive build keys. Macro definitions and captured bindings participate through their defining scopes. Changes to a visible header or source range can cause conservative misses.

The resolver object holds source and binding identities and the environment object holds checked declarations and the kernel expression graph. Content digests protect both objects. Semantic references identify source allocation sites, named members, structural terms, and specialized environments. Local wire indices and member-table slots reconstruct the graph. The importer stages both objects and reattaches deferred source bodies from the current immutable snapshot. Its checked-step ledger must cover the entire emitted unit. A failed import leaves the live checker untouched. Neither package nor module lookup consults earlier cache directories.

## Reproduction

For the historical measurements below, use the harness and fixture from the v0.1.4 tag and build release CLIs at the two revisions listed under Measurements. The current synthetic generator uses ordered imports. Both CLIs passed to the current harness must accept that syntax. Use Python 3 and Linux to run the paired workload. The project directory must be dedicated to this fixture. The results directory must be new.

```sh
python benchmarks/cache/typed_units/compare.py BASELINE_CLI CANDIDATE_CLI PROJECT RESULTS
```

The generator writes 4,096 declarations each in A and B. Both arms use the same project directory, build the base package and seed the focused `app.C` check. Each of five trials starts from a copy of the corresponding seed and applies the two supplied binder edits. The harness checks the same six verified modules and compares stdout for each edit. It retains every CLI report and output alongside the CSV. Limits are 4 GiB virtual address space, 75 seconds in the checker, and 95 seconds in the outer harness.

The official-source cases use a disposable checkout of libs main `8606c3c99e709a27ef60b1b6de4abfe0db60ca7e`. In `std.Data.List.Mapping.Composition.Prop`, rename the induction hypothesis `ih` and its use to `inductionHypothesis`. In `category.Natural.Whiskering.Context.Laws`, rename the bound `u` and its use in the first proof of `precomposeIdentity` to `v`. For each case seed unedited source, run the edited source on the same cache, then run identical edited source on an empty cache.

```sh
python benchmarks/cache/typed_units/official.py CANDIDATE_CLI DISPOSABLE_LIBS_CHECKOUT RESULTS
```

## Composing checked scopes

A package cache miss resolves the requested sources against its verified external packages. The planner takes the transitive closure of module selections, imports, resolved references and enclosing scopes for each requested module. It checks closures in dependency order. A valid stored closure can provide the checked types for a sibling or a transitive importer. The join resolves the receiving scopes, matches semantic resolver sites to live identities, imports the checked kernel environment and maps the verified declaration ledger into the receiving check order. Overlapping closures share the live namespace. A complete package record requires the entire package to pass. Source-order checkpoint builds retain their module-boundary resume path.

Standalone files reserve all top-level module headers before resolving a selected body. They use the same checked-closure objects under a standalone identity. Diagnostics with goals and independent errors still use the editor’s source recovery path. The shared analysis collector orders declarations and references by source location so fresh and restored results expose the same definition locations, field references, types and query outputs.

## Standalone regression coverage

| Earlier failing scenario | Behavior verified after the change |
|---|---|
| Reopen the database and truncate cached objects | A new process can restore all three modules with no fresh checking. Truncated typed objects force a source rebuild. |
| Damage both disjoint closure environments | Four modules rebuild. A subsequent edit checks one module and restores the other three. |
| Edit one importer in the same database and after reopening | The importer checks once. Both its dependency and the independent sibling restore. |
| Declare the importer before its dependency | Source ordering preserves the same result and the same one-module edit. |
| Report a hole with an intact or damaged environment | Restored checking and recovery reproduce the cold diagnostic and goal. Damaged objects produce zero typed hits. |
| Instantiate temporary modules in local contexts | Captured variables, field references and the complete semantic result agree with fresh source checking. |
| Change a structure and navigate its members | The user of the structure is invalidated. The unaffected module is reused and declarations and references retain their source identity. |
| Restore instantiations, program reflection and output | Only the edited consumer checks. Inferred types, normalization output and locations agree with fresh checking. |

The retired standalone mechanisms are persisted verdict lookup, dense runtime checkpoint files and prefix-only disk-hit accounting. A damaged typed object must now be repaired from source or another verified closure. Failed source checks can repeat work for diagnostic recovery. A build with many overlapping dependency closures can spend extra time and disk space on closure construction. Focused package checks still restore a dependency projection and check the requested leaf. Full-library and C07 timings are outside these measurements.

## Measurements

The measured checker is `4864c5615ca662f103573fddefef576c65d8e0fc`. The baseline release binary uses published main `1e7d958d2c199307cb9850bcf1f39b17042cd973`. Both checked the same six paths and yielded identical stdout on each of ten paired edits. The base package had already been built in both arms.

| 4,096-declaration A/B workload | CLI wall s | Worker s | Peak KiB | Fresh steps | Fresh / restored modules | Typed read / write B | Verdict read / write B | Cache B |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Published main, app seed | 11.138 | 10.036 | 517,708 | 8,203 | 4 / 0 | 1,668 / 3,272,372 | 249 / 980,286 | 4,263,473 |
| Checked units, app seed | 12.008 | 11.639 | 548,936 | 8,203 | 4 / 2 | 2,276 / 3,443,348 | 0 / 0 | 3,449,493 |
| Published main, edited median | 9.375 | 8.864 | 573,906 | 8,203 | 4 / 0 | 1,668 / 638,265.5 | 980,309 / 229 | 5,242,359.5 |
| Checked units, edited median | 2.698 | 2.298 | 480,210 | 4 | 1 / 5 | 3,445,624 / 0 | 0 / 0 | 3,449,493 |

The checked-unit run finished earlier on all ten edits. The median paired wall-time saving was 6.527 s, ranging from 5.381 to 8.601 s. Main reported one external typed hit and zero restored modules in its counters. The candidate imported the base package and the typed app dependency projection. Only `app.C` needed new checks. [Raw paired measurements](matched.csv)

Transient projections omit the owned catalog used to supply external consumers. This avoids serializing and reading a label entry for every locally owned expression. A preliminary full-catalog projection at the same requested scope read 6,298,722 B per edit. The compact projection retains external references and verifies the declaration ledger during import.

| Official proof | Run | CLI wall s | Worker s | Peak KiB | Fresh steps | Fresh / restored modules | Typed read / write B | Cache B |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| std | seed | 0.463 | 0.219 | 81,360 | 188 | 22 / 0 | 0 / 143,451 | 145,703 |
| std | edited warm | 0.275 | 0.178 | 79,316 | 3 | 1 / 21 | 143,451 / 0 | 145,703 |
| std | edited cold | 0.297 | 0.199 | 81,568 | 188 | 22 / 0 | 0 / 143,451 | 145,703 |
| category | seed | 0.694 | 0.575 | 120,116 | 88 | 11 / 0 | 0 / 261,917 | 263,426 |
| category | edited warm | 0.360 | 0.249 | 103,788 | 5 | 1 / 10 | 261,917 / 0 | 263,426 |
| category | edited cold | 1.175 | 1.045 | 120,224 | 88 | 11 / 0 | 0 / 261,917 | 263,426 |

The std edited rows are medians of five alternating warm/empty pairs. Warm won four pairs. In the remaining pair the CLI took 0.762 s warm and 0.278 s cold, with worker times of 0.230 s and 0.188 s. A separate instrumented pair measured 27.1 ms inside artifact import, including 3.4 ms of decoding. Cold export took 34.2 ms. Category rows are individual runs. All edited pairs agreed on stdout, verdict and verified paths. Changing the outer std `Mapping(A, B)` parameter sort from `\Set` to `\Prop` while leaving its child alone caused identical warm and cold rejection diagnostics. Each checked 187 steps and imported zero units. [Official measurements](official.csv)

## Validation

The workspace Rust suite passed all 393 tests and the ordinary CLI language suite passed all 414 cases. The workspace CLI regression changes a shared definition and checks its direct and transitive consumers while keeping an independent sibling. It compares output and verified paths on acceptance and diagnostics and verified paths on rejection. The external-child macro regression reverses only the declarations of two equally applicable math macros in a parameterized parent. The same child then rejects on both warm and empty caches.

Removing the typed object references from all four complete package manifests in a diamond build allows reconstruction from other checked scope objects. Removing every typed object requires the same source checking as the cold build. Tests also cover interrupted checkpoints, disjoint scopes, undeclared package dependencies and mutations of captured outer bindings.
