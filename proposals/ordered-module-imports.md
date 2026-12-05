# Ordered module imports and explicit module names

**Proposed rule.** Every module instantiation takes place in the opening `\import` block of the module that selects it. Each alias denotes a fully applied instance. In the body, `@m.f x` selects an exported definition and applies it to a local term. The same instance of `@m` serves every call. Even a closed expression such as `pkg.Values[].zero` requires an import before the body can select `zero`.

## Scope at a module declaration

| Part of the module | Names and operations available there |
| --- | --- |
| `\module Name(parameters)` | Parameter types use the enclosing scope at the declaration and earlier parameters in the same list. A child may mention an alias already bound in its parent. |
| Optional `\import { … };` | Select visible modules, supply their arguments, and bind aliases in source order. Argument expressions can use current and enclosing module parameters and items of inherited or earlier imported instances. |
| Optional `\use { … };` | Select macros from already bound instances. A use entry can rename a macro. |
| Body | Declare terms, types, macros and children. Apply exported definitions and project fields. Ordinary declarations extend the term scope for subsequent declarations. Each child has its own header and opening blocks. |

Each opening block can occur once. The first body item ends the opening even when that item is a child module. A later import is invalid even if its arguments were available at the beginning. Definition binders, proof binders, record fields and later body declarations cannot supply arguments to an import. This draft also excludes unqualified parent body definitions from import arguments. Such definitions remain available to ordinary child declarations according to lexical scope.

An earlier sibling is visible at a child's declaration. A later sibling is out of scope, including when checking the child on its own. An external declaration such as `\module Audit(r: @entry.Receipt);` captures the same environment as an inline declaration at that position. The external file starts with the child's opening blocks or body.

## Import paths and aliases

Suppose the package `accounts` provides these modules.

```text
\module Currency {
  \inductive Coin: \Set := | penny: Coin;
}
\module Ledger(Amount: \Set) {
  \definition UnitOfAccount: \Set := Amount;
  \module Entry {
    \structure Receipt: \Set := { paid: Amount };
  }
}
\module Proofs {
  \macro reflexive($x) := \refl($x);
}
```

A bare package name at the start of an import path selects a manifest dependency. A path starting with `@` selects a visible module. Check each segment with the arguments supplied at that segment. Resolve entries from left to right, including inside a group. An alias becomes available to subsequent entries as soon as its selection succeeds. Trailing commas are allowed. The right-hand side of a named argument is a term expression. For example, `Amount := @money.Coin` uses an existing alias even when it occurs inside a longer import path.

```text
\module Checkout {
  \import {
    accounts.{
      Currency[] \as money,
      Ledger[Amount := @money.Coin] \as book,
      Proofs[] \as proofs,
    },
    @book.Entry[] \as entry,
  };
  \use { @proofs.reflexive };

  \definition paid[r: @entry.Receipt]: @money.Coin := r.paid;
  \module Audit(r: @entry.Receipt) {
    \definition unchanged: r.paid = r.paid := reflexive!{r.paid};
  }
}
```

In a term or type, `@entry.Receipt` selects an item of the bound instance. In `r.paid`, the first name is a term and the second selects its field. A binder may have the same spelling as a module alias. For example, `\definition paid[entry: @entry.Receipt]: @money.Coin := entry.paid;` is well scoped. External module references in parameter types, proofs, Program expressions and macro templates follow the same alias rule.

### Which intermediate names are introduced?

| Import entry inside a module with parameter `Amount` | Names available afterward |
| --- | --- |
| `accounts.Ledger[Amount := Amount].Entry[]` | `@Entry` |
| `accounts.Ledger[Amount := Amount].Entry[] \as entry` | `@entry` |
| `accounts.{Ledger[Amount := Amount] \as book}.{Entry[] \as entry}` | `@book` and `@entry` |

The last row has the same meaning as the following two entries. In either spelling, the child belongs to the ledger instance selected with `Amount`.

```text
\import {
  accounts.Ledger[Amount := Amount] \as book,
  @book.Entry[] \as entry,
};
```

A continuation after a group requires the group to select one parent. A final group may select several siblings. After a group with several entries, a new entry can select a child through the intended parent's alias.

## Choosing an argument per instance or per call

Suppose the package `values` exports these two interfaces. In `At`, selecting an instance fixes `y`. In `Functions`, each call to `m` supplies `y`.

```text
\module At(A: \Set, y: A) {
  \definition m: A := y;
}
\module Functions(A: \Set) {
  \definition m[y: A]: A := y;
}
```

Both consumers below are valid. In `Fixed`, the caller that instantiates the module chooses `x`. In `Client`, two calls to `a` can pass different values in the same module instance.

```text
\module Fixed(A: \Set, x: A) {
  \import { values.At[A := A, y := x] \as chosen };
  \definition a: A := @chosen.m;
}
\module Client(A: \Set) {
  \import { values.Functions[A := A] \as f };
  \definition a[x: A]: A := @f.m x;
}
```

The following consumer is **rejected**. The restriction applies to module selection in expressions, including types, proofs and macro expansions. Spelling a module with `@` cannot turn it into a term function.

```text
\module LocalSelection(A: \Set) {
  \definition a[x: A]: A := values.At[A := A, y := x].m;
}
```

If a provider exports only `At(A, y)`, the consumer cannot abstract its instantiation over a local `x`. When the result is a type together with values or laws about that type, a term definition can return a dependent bundle. A nominal type declared inside a module may depend on instance identity, so the proposal assumes no automatic conversion from a parameterized module to a term family.

### A type and a point chosen at each index

A provider can expose a definition whose result bundles a type with an element of that type. The term argument selects the index. Module lookup is independent of that choice.

```text
\inductive Nat: \Set := | zero: Nat | succ: Nat -> Nat;
\structure Family := {
  Carrier: Nat -> \Set,
  point: \forall (n: Nat) -> Carrier n,
};

\structure Pointed := {
  Carrier: \Set,
  point: Carrier,
};
\definition slot[n: Nat]: Pointed := Pointed {
  Carrier := Nat,
  point := n,
};

\definition assemble[at: Nat -> Pointed]: Family := Family {
  Carrier := \fun (n: Nat) => (at n).Carrier,
  point := \fun (n: Nat) => (at n).point,
};
\definition family: Family := assemble slot;
```

For an arbitrary `at`, the two projections refer to the same index. Checking `Family` substitutes the chosen `Carrier` into the expected type of `point`. Replacing only the second projection with `(at (Nat::succ n)).point` fails because its type refers to a different index. The concrete family also admits `\definition correct[n: Nat]: family.point n = n := \refl(n);`.

This example uses existing declaration bundles and applications. A provider in another package can export `slot` from a module with no index parameter. After importing it as `slots`, a client can write `assemble @slots.slot` when both sides share the same `Nat` and `Pointed` declarations. [Declaration bundles](../docs/language/structure.md#declaration-bundles)

### An indexed family of module structures

The following example uses a proposed library operation. In a projective resolution, the subset predicate and its closure proofs depend on the degree `n`. The operation that equips a submodule of the fixed ambient module with its induced module structure only needs the submodule `S`. Give that operation a term argument. The proposed library definition `inducedBundle[S: Submodule]: Bundle` returns both the subtype on `S.carrier` and its module structure. The ring and ambient module are fixed by the opening imports.

With that interface, the degree-specific constructor and its consumer have the following form. The names `zero`, `addition` and `scalar` denote the closure proofs indexed by degree.

```text
\definition submoduleAt[n: @N.Nat^]: @Submodules.Submodule :=
  @Submodules.Submodule {
    carrier := { x: M.Carrier \where Eligible n x },
    zero := zero n, addition := addition n, scalar := scalar n,
  };

\definition term[n: @N.Nat^]: @Modules.Bundle :=
  @Submodules.inducedBundle (submoduleAt n);

\definition family: Family := Family {
  Carrier := \fun (n: @N.Nat^) => (term n).Carrier,
  space := \fun (n: @N.Nat^) => (term n).space,
};
```

The field `(term n).space` has type `@Modules.Space ((term n).Carrier)`. A provider implementing `inducedBundle` must construct the subtype operations and their laws with `S` in the term context. Placing a local module instantiation `Of[S := S]` inside that definition would still violate the opening-import rule.

## Macro use and visibility

The import block fixes module instances before any use entry is processed. A use entry selects a macro of a visible instance, for example `\use { @proofs.reflexive \as prove_same };`. A direct selection such as `\use { accounts.Proofs[].reflexive };` would instantiate a module and is rejected. A child inherits macros visible at its declaration. An opening block cannot use a local macro declared later in the body. Free names in a template retain their definition-site bindings. The treatment of mutual references between local macro definitions remains open.

## Acceptance examples

Each row describes an independent change to the accepting examples above.

| Change | Expected result |
| --- | --- |
| In `Checkout`, move `Ledger[Amount := @money.Coin]` before `Currency[] \as money`. | Reject the forward reference to `@money`. |
| In `Checkout`, replace `@entry.Receipt` in `paid` with `@book.Entry.Receipt`. | Reject implicit child traversal in a type. |
| Import `accounts.Ledger[Amount := Amount].Entry[]`, then declare `\definition paid[r: @Entry.Receipt]: Amount := r.paid;`. | Accept. The unnamed intermediate ledger still specializes its child. |
| In the preceding case, change the return type to `@book.UnitOfAccount`. | Reject the unbound alias. The chained group introducing both `book` and `entry` permits `\definition paid[r: @entry.Receipt]: @book.UnitOfAccount := r.paid;`. |
| In `Fixed`, bind `x` only on the definition of `a`, leaving the import in place. | Reject the unbound `x` in the import. |
| In `Checkout`, move the use block after `Audit`. | Reject the late use block. A later parent declaration cannot supply a child's macro. |
| In `Checkout`, omit `paid` and move the import of `entry` into `Audit`. | Reject `@entry` in the child's parameter type. |
| After the first definition, add `\import { accounts.Currency[] \as otherMoney };`. | Reject the late import even though it has no arguments. |
| Introduce the same alias twice in one import block. | Reject the duplicate binding at the second entry. |
| In `Checkout`, change a reference to `@money.Coin` into `accounts.Currency[].Coin`. | Reject the body instantiation even though the selected module and arguments match an earlier import. |
| In `Checkout`, replace `\use { @proofs.reflexive };` with `\use { accounts.Proofs[].reflexive };`. | Reject the instantiation in the use block. |
| In `assemble`, select the carrier at `n` and the point at `Nat::succ n`. | Reject the type mismatch for arbitrary `at`. |
