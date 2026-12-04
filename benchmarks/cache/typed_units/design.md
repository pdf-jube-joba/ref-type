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
