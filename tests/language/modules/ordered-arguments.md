# Checking arguments of ordered imports

## A child takes a value of a specialized Program datatype

The child accepts a constructor of its parent's specialized datatype. A single chain and a continuation through the parent alias produce values of the same type.

```toml case
id = "ordered-child-program-arguments-share-parent-instance"
scope = "module"
expect = "accept"
```

```ref
\module Data { \inductive Unit: \VType := | unit: Unit; }
\module Parent(A: \VType) {
  \inductive Wrap: \VType := | wrap: A -> Wrap;
  \module Child(x: Wrap) { \definition value: Wrap := x; }
}
\module Client {
  \import {
    @Data[] \as d,
    @Parent[A := @d.Unit] \as p,
    @Parent[A := @d.Unit].Child[x := @p.Wrap::wrap @d.Unit::unit] \as direct,
    @p.Child[x := @p.Wrap::wrap @d.Unit::unit] \as nested,
  };
  \definition left: @p.Wrap := @direct.value;
  \definition right: @p.Wrap := @nested.value;
}
```

## A constructor from another parent instance

Each child requires the datatype from its own parent. The constructor carries the type argument of the first parent through to the second child's argument check.

```toml case
id = "ordered-child-program-arguments-reject-other-parent"
scope = "module"
expect = "reject"
```

```ref
\module Data {
  \inductive Unit: \VType := | unit: Unit;
  \inductive Other: \VType := | other: Other;
}
\module Parent(A: \VType) {
  \inductive Wrap: \VType := | wrap: A -> Wrap;
  \module Child(x: Wrap) {}
}
\module Client {
  \import {
    @Data[] \as d,
    @Parent[A := @d.Unit] \as p,
    @Parent[A := @d.Other].Child[x := @p.Wrap::wrap @d.Unit::unit] \as wrong,
  };
}
```

## A fully applied module with an empty structure parameter

The caller supplies the structure value even when it has zero fields.

```toml case
id = "ordered-module-requires-zero-field-structure-argument"
scope = "module"
expect = "reject"
```

```ref
\structure Empty := {};
\module Provider(witness: Empty) { \module Child {} }
\module Client {
  \import { @Provider[].Child[] \as wrong };
}
```

```toml case
id = "ordered-module-accepts-supplied-zero-field-structure"
scope = "module"
expect = "accept"
```

```ref
\structure Empty := {};
\module Provider(witness: Empty) { \module Child {} }
\module Client(w: Empty) {
  \import { @Provider[witness := w].Child[] \as accepted };
}
```

## A dependent argument through a specialized child

The application of the imported law uses the same carrier and ring index in each generated declaration, including the checks inside its argument type.

```toml case
id = "dependent-guard-keeps-specialized-ancestor"
scope = "module"
expect = "accept"
```

```ref
\inductive Space[R: \Set, ring: R, X: \Set]: \Set := | tag: X -> Space;
\structure Bundle[R: \Set, ring: R] := { Carrier: \Set, space: Space[R, ring, Carrier] };
\structure Family[R: \Set, ring: R, I: \Set] := { Carrier: I -> \Set, space: \forall (x: I) -> Space[R, ring, Carrier x] };
\module Provider(R: \Set, ring: R) {
  \definition bundle[A: Bundle[R, ring]]: Bundle[R, ring] := Bundle[R, ring] { Carrier := A.Carrier, space := A.space };
  \definition carrier[A: Bundle[R, ring]]: \Set := A.Carrier;
  \definition keep[A: Bundle[R, ring]][x: carrier A]: carrier A := x;
  \module Terms {
    \definition law[A: Bundle[R, ring]][x: carrier (bundle A)]: keep (bundle A) x = x := \refl(x);
  }
}
\module Consumer(R: \Set, ring: R, I: \Set, family: Family[R, ring, I]) {
  \import { @Provider[R := R, ring := ring] \as P, @P.Terms[] \as T };
  \definition bundle[x: I]: Bundle[R, ring] := Bundle[R, ring] { Carrier := family.Carrier x, space := family.space x };
  \definition useLaw[x: I][a: family.Carrier x]: a = a := @T.law (bundle x) a;
}
```
