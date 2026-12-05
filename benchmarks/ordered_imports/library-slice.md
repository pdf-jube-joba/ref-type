# Migrating a degree-indexed module structure

Run the bounded library smoke from the checker checkout. The first argument is a local clone of `ref-type-libs` containing commit `8606c3c99e709a27ef60b1b6de4abfe0db60ca7e`. The last argument is a new directory for sources, caches and driver reports.

```sh
cargo build --release -p cli
python3 benchmarks/ordered_imports/check_libraries.py /path/to/ref-type-libs target/release/cli /tmp/library-imports-run
```

The smoke extracts source from the named Git object, writes four packages and runs the original `scripts/check.py` with a source snapshot. It checks the standard list composition proof and the degree-indexed family in `double_complexes.NonnegativeChain.Over.ProjectiveResolution`. A second process checks the leaf after renaming its law-provider alias, records actual typed imports and compares verified module paths. Another invocation checks the complete generated package. Each negative case runs in both the populated cache and a fresh workspace and compares the full diagnostic after removing the workspace path. The smoke also checks the list composition proof with an inherited macro under both inline and external child declarations. It checks each layout with the focused and package commands. Editing a later parent definition preserves the proof. Editing an earlier definition captured by the macro makes the same child fail. For each edit the driver compares diagnostics and verified paths with a fresh process and empty cache. The generated workspaces and reports remain in the output directory.

## Library change

The old `Slot[n := n]` module builds a submodule of the ambient module and passes it to `Of[S := submodule]`. In the migration the ambient module is fixed by opening imports. The submodule and degree vary through ordinary term arguments.

```text
\definition Carrier[S: Submodule]: \Set := \Cast[V] (S.carrier);
\definition inducedBundle[S: Submodule]: Bundle := Bundle {
  Carrier := Carrier S,
  space := moduleSpace S,
};

\definition term[n: @N.Nat^]: @Modules.Bundle :=
  @Submodules.inducedBundle (submoduleAt n);
\definition family: Family := Family {
  Carrier := \fun (n: @N.Nat^) => (term n).Carrier,
  space := \fun (n: @N.Nat^) => (term n).space,
};
```

The generator lifts the subtype carrier, additive group, zero, addition, negation, scalar action and module-space laws from the original `module_theory.Module.Over.Of.Submodule.Of` source by binding `S` on each definition. The module-space proof still uses the checked additive subgroup and the ambient scalar laws. The consumer retains `ProjectiveResolution.Eligible` and the degree-indexed zero, addition and scalar closure proofs from `ProjectiveResolution/Slot.ref`.

A nominal witness verifies the carrier index by definitional conversion.

```text
\inductive CarrierWitness[A: \Set]: \Set := | witness: CarrierWitness;
\definition carrierIsCast[S: Submodule][w: CarrierWitness[(inducedBundle S).Carrier]]:
  CarrierWitness[\Cast[V] (S.carrier)] := w;
```

Replacing the expected index with the ambient `V` fails. Selecting `(term (@N.Nat^::succ n)).space` with the carrier at `n` also fails.

## Coverage

The generated packages contain the declarations needed for these two examples. The ordinary library macros and group, ring, subgroup and subtype proofs are checked from source. For the group identities, the migration selects the existing law fields of the group parameter directly. The group imports in the module laws use the exported `ringModuleAsCommutativeGroup` and `additiveGroup` functions as import arguments. Unrelated sibling declarations and the later differential, augmentation, exactness and projectivity proofs are outside this slice. The full pinned library tree still contains legacy imports and requires a separate migration before its driver can enumerate all modules.

| Release CLI run | Verified paths | Freshly checked paths | Source steps | Typed object imports |
| --- | ---: | ---: | ---: | ---: |
| Focused `ProjectiveResolution` | 25 | 25 | 172 | 0 |
| Same leaf after renaming its provider alias | 25 | 1 | 24 | 30 |
| Complete generated `double_complexes` package | 29 | 29 | 172 | 0 |

The smoke compares the two sets of focused paths and checks that both `Over.Laws` and `Over.Submodule` appear among the restored providers. An import counts a typed object read. Several objects can supply one module.
