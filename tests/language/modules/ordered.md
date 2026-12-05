# Ordered imports and explicit module names

## Checkout and its ledger

The accounts dependency supplies a nominal currency, a receipt specialized to the ledger's currency, and an equality macro. Each checkout below uses the same provider. The accepting checkout also uses an alias and a term binder both named `entry`.

```toml scenario
id = "checkout"
scope = "package"
entry = "shop"
```

```toml file=accounts/ref.toml
[package]
name = "accounts"
```

```ref file=accounts/src/root.ref
\module Currency {
  \inductive Coin: \Set := | penny: Coin;
  \structure Purse: \Set := { cash: Coin };
  \definition purse: Purse := Purse { cash := Coin::penny };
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

```toml file=shop/ref.toml
[package]
name = "shop"
[dependencies]
accounts = { path = "../accounts" }
```

```toml step
id = "ordered-group-and-inherited-use"
expect = "accept"
```

```ref file=shop/src/root.ref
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
  \definition paid[entry: @entry.Receipt]: @money.Coin := entry.paid;
  \definition penny: @money.Coin := @money.Coin::penny;
  \definition cash: @money.Coin := @money.purse.cash;
  \module Audit(r: @entry.Receipt) {
    \definition unchanged: r.paid = r.paid := reflexive!{r.paid};
  }
  \module ExternalAudit(r: @entry.Receipt);
}
```

```ref file=shop/src/Checkout/ExternalAudit.ref
\definition unchanged: r.paid = r.paid := reflexive!{r.paid};
```

```toml step
id = "forward-reference-inside-group"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout {
  \import { accounts.{Ledger[Amount := @money.Coin] \as book, Currency[] \as money} };
}
```

```toml step
id = "implicit-child-traversal"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout(Amount: \Set) {
  \import { accounts.Ledger[Amount := Amount] \as book, @book.Entry[] \as entry };
  \definition paid[r: @book.Entry.Receipt]: Amount := r.paid;
}
```

```toml step
id = "unnamed-intermediate-parent"
expect = "accept"
```

```ref file=shop/src/root.ref
\module Checkout(Amount: \Set) {
  \import { accounts.Ledger[Amount := Amount].Entry[] };
  \definition paid[r: @Entry.Receipt]: Amount := r.paid;
}
```

```toml step
id = "unbound-intermediate-alias"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout(Amount: \Set) {
  \import { accounts.Ledger[Amount := Amount].Entry[] };
  \definition paid[r: @Entry.Receipt]: @book.UnitOfAccount := r.paid;
}
```

```toml step
id = "unbound-intermediate-original-name"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout(Amount: \Set) {
  \import { accounts.Ledger[Amount := Amount].Entry[] \as entry };
  \definition paid[r: @entry.Receipt]: @Ledger.UnitOfAccount := r.paid;
}
```

```toml step
id = "all-intermediate-arguments-required"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout {
  \import { accounts.Ledger[].Entry[] \as entry };
}
```

```toml step
id = "group-exports-intermediate-and-leaf"
expect = "accept"
```

```ref file=shop/src/root.ref
\module Checkout(Amount: \Set) {
  \import { accounts.{Ledger[Amount := Amount] \as book}.{Entry[] \as entry} };
  \definition paid[r: @entry.Receipt]: @book.UnitOfAccount := r.paid;
}
```

```toml step
id = "continued-group-needs-one-parent"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout(Amount: \Set) {
  \import { accounts.{Ledger[Amount := Amount] \as left, Ledger[Amount := Amount] \as right}.{Entry[]} };
}
```

```toml step
id = "use-after-child"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout {
  \import { accounts.Proofs[] \as proofs };
  \module Audit(A: \Set, x: A) {
    \definition unchanged: x = x := reflexive!{x};
  }
  \use { @proofs.reflexive };
}
```

```toml step
id = "child-header-precedes-child-opening"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout(Amount: \Set) {
  \import { accounts.Ledger[Amount := Amount] \as book };
  \module Audit(r: @entry.Receipt) {
    \import { @book.Entry[] \as entry };
  }
}
```

```toml step
id = "import-after-definition"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout {
  \definition P: \Prop := \forall (P: \Prop) -> P;
  \import { accounts.Currency[] \as otherMoney };
}
```

```toml step
id = "duplicate-alias"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout {
  \import { accounts.Currency[] \as money, accounts.Currency[] \as money };
}
```

```toml step
id = "closed-instantiation-in-type"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout {
  \import { accounts.Currency[] \as money };
  \definition penny: accounts.Currency[].Coin := @money.Coin::penny;
}
```

```toml step
id = "macro-use-may-only-select-a-bound-instance"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout {
  \import { accounts.Proofs[] \as proofs };
  \use { accounts.Proofs[].reflexive };
}
```

```toml step
id = "two-opening-import-blocks"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout {
  \import { accounts.Currency[] \as money };
  \import { accounts.Proofs[] \as proofs };
}
```

```toml step
id = "two-opening-use-blocks"
expect = "reject"
```

```ref file=shop/src/root.ref
\module Checkout {
  \import { accounts.Proofs[] \as proofs };
  \use { @proofs.reflexive \as first };
  \use { @proofs.reflexive \as second };
}
```

## Choosing a value per instance or per call

An instance of `At` captures both arguments. An instance of `Functions` exports a function whose argument can vary at each call. The nominal `Token` distinguishes specializations with different values, while equivalent arguments and different aliases denote the same type.

```toml scenario
id = "fixed-and-per-call"
scope = "package"
entry = "client"
```

```toml file=values/ref.toml
[package]
name = "values"
```

```ref file=values/src/root.ref
\module At(A: \Set, y: A) {
  \definition m: A := y;
  \inductive Token: \Set := | token: Token;
}
\module Functions(A: \Set) {
  \definition m[y: A]: A := y;
}
```

```toml file=client/ref.toml
[package]
name = "client"
[dependencies]
values = { path = "../values" }
```

```toml step
id = "fixed-instance-and-per-call-values"
expect = "accept"
```

```ref file=client/src/root.ref
\module Fixed(A: \Set, x: A) {
  \import { values.At[A := A, y := x,] \as chosen, };
  \definition a: A := @chosen.m;
  \definition law: a = x := \refl(x);
}
\module Client(A: \Set) {
  \import { values.Functions[A := A] \as f };
  \definition a[x: A]: A := @f.m x;
  \definition first[x, y: A]: a x = x := \refl(x);
  \definition second[x, y: A]: a y = y := \refl(y);
}
```

```toml step
id = "equivalent-arguments-share-nominal-token"
expect = "accept"
```

```ref file=client/src/root.ref
\module Fixed(A: \Set, x: A) {
  \import {
    values.Functions[A := A] \as f,
    values.At[A := A, y := @f.m x] \as left,
    values.At[A := A, y := x] \as right,
  };
  \definition same[t: @left.Token]: @right.Token := t;
}
```

```toml step
id = "different-arguments-distinguish-nominal-tokens"
expect = "reject"
```

```ref file=client/src/root.ref
\module Fixed(A: \Set, x: A, y: A) {
  \import { values.At[A := A, y := x] \as left, values.At[A := A, y := y] \as right };
  \definition different[t: @left.Token]: @right.Token := t;
}
```

```toml step
id = "local-binder-cannot-supply-opening"
expect = "reject"
```

```ref file=client/src/root.ref
\module Fixed(A: \Set) {
  \import { values.At[A := A, y := x] \as chosen };
  \definition a[x: A]: A := @chosen.m;
}
```

```toml step
id = "selecting-an-instance-inside-a-term"
expect = "reject"
```

```ref file=client/src/root.ref
\module LocalSelection(A: \Set) {
  \definition a[x: A]: A := values.At[A := A, y := x].m;
}
```

```toml step
id = "missing-argument"
expect = "reject"
```

```ref file=client/src/root.ref
\module Client(A: \Set) {
  \import { values.At[A := A] \as chosen };
}
```

```toml step
id = "duplicate-argument"
expect = "reject"
```

```ref file=client/src/root.ref
\module Client(A: \Set, x: A) {
  \import { values.At[A := A, A := A] \as chosen };
}
```

```toml step
id = "too-many-arguments"
expect = "reject"
```

```ref file=client/src/root.ref
\module Client(A: \Set, x: A) {
  \import { values.At[A := A, y := x, z := x] \as chosen };
}
```

```toml step
id = "unknown-name-at-the-expected-arity"
expect = "reject"
```

```ref file=client/src/root.ref
\module Client(A: \Set, x: A) {
  \import { values.At[A := A, z := x] \as chosen };
}
```

```toml step
id = "wrong-dependent-argument-type"
expect = "reject"
```

```ref file=client/src/root.ref
\module Client(A: \Set, B: \Set, x: B) {
  \import { values.At[A := A, y := x] \as chosen };
}
```

```toml step
id = "parent-term-cannot-supply-child-opening"
expect = "reject"
```

```ref file=client/src/root.ref
\module Parent(A: \Set, x: A) {
  \definition earlier: A := x;
  \module Child {
    \import { values.At[A := A, y := earlier] \as chosen };
  }
}
```

```toml step
id = "inherited-macro-uses-a-parent-parameter-in-child-opening"
expect = "accept"
```

```ref file=client/src/root.ref
\module Parent(A: \Set, x: A) {
  \macro supplied() := x;
  \module Child {
    \import { values.At[A := A, y := supplied!{}] \as chosen };
    \definition same: @chosen.m = x := \refl(x);
  }
}
```

```toml step
id = "inherited-macro-uses-its-imported-provider"
expect = "accept"
```

```ref file=client/src/root.ref
\module Templates(A: \Set, x: A) {
  \definition selected: A := x;
  \macro supplied() := selected;
}
\module Parent(A: \Set, x: A, B: \Set, y: B) {
  \import { @Templates[A := B, x := y] \as templates };
  \use { @templates.supplied };
  \module Child {
    \import { values.At[A := B, y := supplied!{}] \as chosen };
    \definition same: @chosen.m = y := \refl(y);
  }
}
```

```toml step
id = "inherited-macro-cannot-capture-parent-body-term-for-opening"
expect = "reject"
```

```ref file=client/src/root.ref
\module Parent(A: \Set, x: A) {
  \definition earlier: A := x;
  \macro supplied() := earlier;
  \module Child {
    \import { values.At[A := A, y := supplied!{}] \as chosen };
  }
}
```

```toml step
id = "body-macro-cannot-supply-its-own-opening"
expect = "reject"
```

```ref file=client/src/root.ref
\module Parent(A: \Set, x: A) {
  \import { values.At[A := A, y := supplied!{}] \as chosen };
  \macro supplied() := x;
}
```

```toml step
id = "module-is-not-a-term-function"
expect = "reject"
```

```ref file=client/src/root.ref
\module Client(A: \Set, x: A) {
  \import { values.At[A := A, y := x] \as chosen };
  \definition bad: A := @chosen x;
}
```

## Child declaration boundaries and macro hygiene

The imported macro selects the provider's `@source` even when the client binds the same alias to an incompatible instance. Both forms of child declaration see the earlier ordinary definition, earlier sibling, inherited alias and macro use.

```toml scenario
id = "child-boundaries"
scope = "package"
```

```ref file=src/Parent/External.ref
\import { @Earlier[] \as sibling };
\definition inherited: @source.T := earlier;
\definition viaSibling: @source.T := @sibling.value;
\definition fromTemplate: @source.T := captured!{};
```

```toml step
id = "inline-and-external-children"
expect = "accept"
```

```ref file=src/root.ref
\module Types(A: \Set, x: A) {
  \definition T: \Set := A;
  \definition value: A := x;
}
\module Templates(A: \Set, x: A) {
  \import { @Types[A := A, x := x] \as source };
  \macro select() := @source.value;
}
\module Parent(A: \Set, x: A) {
  \import {
    @Types[A := A, x := x] \as source,
    @Templates[A := A, x := x] \as templates,
  };
  \use { @templates.select \as captured };
  \definition earlier: @source.T := x;
  \module Earlier {
    \definition value: @source.T := earlier;
  }
  \module Inline {
    \import { @Earlier[] \as sibling };
    \definition inherited: @source.T := earlier;
    \definition viaSibling: @source.T := @sibling.value;
    \definition fromTemplate: @source.T := captured!{};
  }
  \module External;
}
\module Shadow(A: \Set, x: A, B: \Set, y: B) {
  \import {
    @Types[A := B, x := y] \as source,
    @Templates[A := A, x := x] \as templates,
  };
  \use { @templates.select \as captured };
  \definition capturedValue: A := captured!{};
  \definition localValue: B := @source.value;
}
```

```toml step
id = "later-sibling-inline"
expect = "reject"
```

```ref file=src/root.ref
\module Parent {
  \module Inline {
    \import { @Later[] \as sibling };
  }
  \module Later {}
}
```

```toml step
id = "later-sibling-external"
expect = "reject"
```

```ref file=src/root.ref
\module Parent {
  \module External;
  \module Later {}
}
```

```ref file=src/Parent/External.ref
\import { @Later[] \as sibling };
```

```toml step
id = "later-parent-macro"
expect = "reject"
```

```ref file=src/root.ref
\module Parent(A: \Set, x: A) {
  \module Child {
    \definition bad: A := supplied!{};
  }
  \macro supplied() := x;
}
```

```toml step
id = "later-parent-macro-external"
expect = "reject"
```

```ref file=src/root.ref
\module Parent(A: \Set, x: A) {
  \module External;
  \macro supplied() := x;
}
```

```ref file=src/Parent/External.ref
\definition bad: A := supplied!{};
```

```toml step
id = "later-parent-declaration"
expect = "reject"
```

```ref file=src/root.ref
\module Parent(A: \Set, x: A) {
  \module Child {
    \definition bad: A := later;
  }
  \definition later: A := x;
}
```

A grandchild in a separate file inherits its grandparent's scope at the declaration of the intermediate module. The two edits change only the grandchild.

```toml step
id = "grandchild-sees-declarations-before-middle"
expect = "accept"
```

```ref file=src/root.ref
\module Parent(A: \Set, x: A) {
  \definition earlier: A := x;
  \macro before() := earlier;
  \module Middle;
  \definition later: A := x;
  \macro after() := later;
}
```

```ref file=src/Parent/Middle.ref
\module Grandchild;
```

```ref file=src/Parent/Middle/Grandchild.ref
\definition fromTerm: A := earlier;
\definition fromMacro: A := before!{};
```

```toml step
id = "grandchild-cannot-see-later-grandparent-term"
expect = "reject"
```

```ref file=src/Parent/Middle/Grandchild.ref
\definition fromTerm: A := later;
```

```toml step
id = "grandchild-cannot-see-later-grandparent-macro"
expect = "reject"
```

```ref file=src/Parent/Middle/Grandchild.ref
\definition fromMacro: A := after!{};
```

## Body references in proof, Program and macro syntax

A sibling provides mathematical and Program constructors. The accepting client selects those constructors from its bound instance. Each later step changes just one use site.

```toml scenario
id = "body-references"
scope = "package"
```

```ref file=src/root.ref
\module Names {
  \inductive Unit: \Set := | unit: Unit;
  \inductive Bit: \VType := | one: Bit;
}
\module Client;
```

```toml step
id = "explicit-references"
expect = "accept"
```

```ref file=src/Client.ref
\import { @Names[] \as n };
\definition same: @n.Unit::unit = @n.Unit::unit := \refl(@n.Unit::unit);
\definition give: \F(@n.Bit) := \return(@n.Bit::one);
\macro selected() := @n.Unit::unit;
\definition fromMacro: @n.Unit := selected!{};
```

```toml step
id = "instantiation-in-proof"
expect = "reject"
```

```ref file=src/Client.ref
\import { @Names[] \as n };
\definition same: @n.Unit::unit = @n.Unit::unit := \refl(@Names[].Unit::unit);
```

```toml step
id = "instantiation-in-program"
expect = "reject"
```

```ref file=src/Client.ref
\import { @Names[] \as n };
\definition give: \F(@n.Bit) := \return(@Names[].Bit::one);
```

```toml step
id = "instantiation-in-macro-template"
expect = "reject"
```

```ref file=src/Client.ref
\import { @Names[] \as n };
\macro selected() := @Names[].Unit::unit;
\definition fromMacro: @n.Unit := selected!{};
```

```toml step
id = "bare-alias-is-not-a-module-reference-in-a-type"
expect = "reject"
```

```ref file=src/Client.ref
\import { @Names[] \as n };
\definition value: n.Unit := @n.Unit::unit;
```

## A dependent family selected per call

The two projections of an arbitrary `at n` share a carrier. Substituting the concrete `slot` also computes the chosen point.

```toml scenario
id = "dependent-family"
scope = "package"
```

```ref file=src/root.ref
\module Example {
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
  \module Client;
}
```

```toml step
id = "concrete-family-point-equation"
expect = "accept"
```

```ref file=src/Example/Client.ref
\definition assemble[at: Nat -> Pointed]: Family := Family {
  Carrier := \fun (n: Nat) => (at n).Carrier,
  point := \fun (n: Nat) => (at n).point,
};
\definition family: Family := assemble slot;
\definition correct[n: Nat]: family.point n = n := \refl(n);
```

```toml step
id = "carrier-and-point-at-different-indices"
expect = "reject"
```

```ref file=src/Example/Client.ref
\definition assemble[at: Nat -> Pointed]: Family := Family {
  Carrier := \fun (n: Nat) => (at n).Carrier,
  point := \fun (n: Nat) => (at (Nat::succ n)).point,
};
```

## Indexed subtype bundles

The provider constructs a bundle for each submodule passed to its definition. A client can use the bundle's two dependent fields at the same index. The last definition checks that the carrier reduces to the cast of the chosen subset.

```toml scenario
id = "indexed-subtype-bundle"
scope = "package"
```

```ref file=src/root.ref
\module Submodules(A: \Set) {
  \structure Submodule := { carrier: \Pow A };
  \structure Space[C: \Set]: \Set := { identity: C -> C };
  \structure Bundle := { Carrier: \Set, space: Space[Carrier] };
  \definition inducedBundle[S: Submodule]: Bundle := Bundle {
    Carrier := \Cast[A] (S.carrier),
    space := Space[\Cast[A] (S.carrier)] {
      identity := \fun (x: \Cast[A] (S.carrier)) => x,
    },
  };
}
\module Resolution(A: \Set) {
  \import { @Submodules[A := A] \as sub };
  \structure Family := {
    Carrier: A -> \Set,
    space: \forall (n: A) -> @sub.Space[Carrier n],
  };
  \definition submoduleAt[n: A]: @sub.Submodule :=
    @sub.Submodule { carrier := { x: A \where x = n } };
  \definition term[n: A]: @sub.Bundle := @sub.inducedBundle (submoduleAt n);
  \module Assembly;
}
```

```toml step
id = "carrier-reduces-to-subtype"
expect = "accept"
```

```ref file=src/Resolution/Assembly.ref
\definition family: Family := Family {
  Carrier := \fun (n: A) => (term n).Carrier,
  space := \fun (n: A) => (term n).space,
};
\definition carrierAt[n: A][x: family.Carrier n]: \Cast[A] ((submoduleAt n).carrier) := x;
```

```toml step
id = "space-at-different-index"
expect = "reject"
```

```ref file=src/Resolution/Assembly.ref
\definition family[k: A]: Family := Family {
  Carrier := \fun (n: A) => (term n).Carrier,
  space := \fun (n: A) => (term k).space,
};
```
