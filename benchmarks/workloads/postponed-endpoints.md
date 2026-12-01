# Postponed equality endpoints

## Library comparison

[ref-type-libs #293](https://github.com/pdf-jube-joba/ref-type-libs/pull/293)
records a finite-coefficient elaboration rejection resolved by specifying proof
endpoints. The original failed input and diagnostic were unavailable. The
merged proof that connects the finite coefficient to zero, named `zeroTerm`,
first appears in commit `20473987` with all the endpoints already specified.

In an isolated checkout of ref-type-libs at
`466aa3687f3fab2fd2402243844d21d3eb8f1bfe`, the file is
`libs/analysis/pseudodifferential_calculus/src/Euclidean/AmplitudeReduction/Compact/MixedJets/For/Higher/OffDiagonal.ref`.
Only replace the beginning of the call, leaving the two proof arguments and
the declared result of `zeroTerm` intact.

```diff
-  trans!{Complex.Complex} (Expansion.at (Expansion.terms k) z r c)
-    (\parent.Coefficients[x := Blocks.left z, xi := Blocks.right z].coefficient k Word::nil) C.zero
+  trans!{Complex.Complex} _ _ _
```

```sh
python3 scripts/check.py run --scope changed \
  --since f78701036b6d7ff8d006f6a012f21412082166a6 \
  --package pseudodifferential_calculus \
  --module pseudodifferential_calculus.Euclidean.AmplitudeReduction.Compact.MixedJets.For.Higher.OffDiagonal \
  --module-only --checker "$CHECKER" --time-limit-seconds 480 --json
```

The annotated source passed from an empty cache with a release build of the
second parent of checker main `7d3aa52a53c50c9355cc564b47e4ba293ac768c5`.
The second parent and main have identical trees. The erased input passed
in a subsequent run using that cache and with an empty private cache on the
published v0.1.2 executable. The wrapper reported a freshly checked target on all three
runs. The worker verified 1,453 modules each time, with 1,453 fresh on the
two empty-cache runs and 108 fresh on the warm erased run. The edited input
fingerprint was `e676b940406682a3c7572d227c22f57747ccf0c980bcc1064429ede977957513`.
The library run used executable SHA-256
`70b33cdbae75ddd750b743254ca592fac0fbc24262971b59e2a97ca201f9f172`
for main's tree and
`2a435d8ad48acc8f1365d82433861c9a52f6650cc0c5ac1b9849a77cb8eda767`
for v0.1.2. This edit did not recover the historical failure.

## Standalone analogue

The [small source case](../../tests/language/metavariables/equality-endpoints.md)
uses the same transitivity shape under expected type `a = c`. Replacing the
explicit function in the middle endpoint with `_` fails on the baseline
with insufficient information. Running the probe with `--no-cache --diagnostics
detailed --no-progress` reports residual equations for both proof arguments.
After solving the outer endpoint holes, these require converting the
application of the unknown function to `f (g u)`. The equations are generated.
They remain blocked at a function application with a flexible head and a
different rigid argument on the other side. A hole for the entire middle value
is inferable here. This case therefore isolates one blocked higher-order
shape and makes no claim about the historical A14 failure. The permanent tests
cover the annotated composition and an incompatible proof with a different
middle endpoint. The diagnostic probe is outside the compatibility contract.

The `postponed-endpoints` workload first checks the left proof against a
typed binding whose endpoint contains the unknown function. The right proof
provides the missing information as an equality of functions given to `pin`.
Without the typed binding, the function can be assigned before the left proof
is checked. Each declaration has fresh holes, two equality proofs and a checked
conclusion. The generated source is deterministic. The workload runner verifies
that both modules are freshly checked and uses `--no-cache`.

## Reproduce the baseline

```sh
cargo build --locked --release -p cli
CHECKER="$(mktemp /tmp/ref-type-endpoints.XXXXXX)"
strip --strip-debug -o "$CHECKER" target/release/cli
chmod +x "$CHECKER"
python3 tests/run.py tests/language/metavariables/equality-endpoints.md --command "$CHECKER"
python3 benchmarks/bench.py workloads --families postponed-endpoints --sizes 64 4096 \
  --runs 3 --binary "$CHECKER" --seconds 45 --output /tmp/endpoints-wall.json
python3 benchmarks/bench.py workloads --families postponed-endpoints --sizes 64 4096 \
  --runs 3 --binary "$CHECKER" --seconds 45 \
  --profile-costs kernel.meta,source.load --output /tmp/endpoints-cost.json
```

## Measured baseline

The benchmark used a Rust 1.100.0 release build of checker main
`7d3aa52a53c50c9355cc564b47e4ba293ac768c5` on Debian 13 with an AMD EPYC
9V74 and a four-CPU cgroup quota. The stripped executable SHA-256 was
`5aa6a0070dfb209b619511c531e495a1234628da270e8e0cd3e583defe742399`.
The pilot checked 8, 128 and 512 declarations. The final small size covers
64 declarations and the large size provides several seconds of fresh checking.

| Proofs | Wall s, median (individual) | CPU s, median | Peak RSS KiB, max | Source load ms | Unify calls / ms | Solve pending calls / ms |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 0.062 (0.063, 0.062, 0.062) | 0.052 | 21,096 | 1.685 | 256 / 3.666 | 134 / 4.758 |
| 4,096 | 7.039 (7.039, 6.650, 7.184) | 7.031 | 344,696 | 115.685 | 16,384 / 294.241 | 8,198 / 400.917 |

Wall, total user plus system CPU and RSS are from the three unprofiled
runs per size. The last three columns use inclusive scope times from three
separate profiled runs, with times reported as medians. Source load includes
loading and parsing. Every run accepted with two freshly checked modules
and zero result or environment bytes written to disk.

| Proofs | Workload source SHA-256 | Checked declaration steps |
|---:|---|---:|
| 64 | `bc4ab891bc391d9763a76f6cc21d789c5f78298275ec857a81f61b6b7ca61d3f` | 68 |
| 4,096 | `703bbd51bbd090fde025c2184ba1eb4fd927ab1fd749d495d8eda84a1ddfa8ec` | 4,100 |

A separate diagnostic build counted the blocked result in
`MetaContext::unify` and the successful retry of a `Constraint::Equal` in
`MetaContext::solve_pending`. It recorded 64 postponed and 64 solved
equalities for the small size, and 4,096 postponed and 4,096 solved for the
large size. In the standalone function-hole probe, it recorded two postponed
equalities and two retries that remained blocked. These counters were
temporary and the baseline timings use the unchanged checker. The workload
scales the number of independent declarations with this retry, so it measures
accumulated unification cost across declarations. It does not establish how
runtime scales with a single large pending queue.
