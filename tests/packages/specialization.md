# Module specialization

## Swapping parent arguments

Swapping parent module type arguments substitutes each child's type alias once with the corresponding arguments.

```toml case
id = "child-type-aliases-substitute-overlapping-parent-arguments-once"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Maps(A, B: \Set) {
  \definition Source: \Set := \Pow A;
  \definition Target: \Set := \Pow B;
  \module At(U: Source, V: Target) {}
}
\module After(A, B, C: \Set) {
  \import {
    @Maps[A := A, B := B] \as Current,
    @Maps[A := B, B := C] \as Next,
  };
  \module On(V: @Current.Target, W: \Pow C) {
    \import { @Next.At[U := V, V := W] \as Applied };
  }
}
```

## Dependent signature guard

The generated and original bundles have matching Carriers, allowing proofs that retain the parent's type arguments.

```toml case
id = "explicit-guards-preserve-parent-arguments-in-dependent-signatures"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Base(R: \Set) {
  \structure Law[V: \Set]: \Set := { apply: R -> V };
  \definition Space[V: \Set]: \Set := Law[V];
  \structure Bundle := { Carrier: \Set, space: Space Carrier };
  \module Take(B: Bundle) {}
  \definition MapBetween[A, B: Bundle]: \Set := A.Carrier -> B.Carrier;
  \definition Property[A, B: Bundle][f: MapBetween A B]: \Prop := \forall (x: B.Carrier) -> x = x;
}
\module Wrapper(R: \Set) {
  \import { @Base[R := R] \as B };
  \inductive Unit: \Set := | unit: Unit;
  \module At(M: @B.Bundle) {
    \definition Carrier[n: Unit]: \Set := M.Carrier;
    \definition space[n: Unit]: @B.Space (Carrier n) := M.space;
    \definition bundle[n: Unit]: @B.Bundle := @B.Bundle { Carrier := Carrier n, space := space n };
    \definition proof: @B.Property (bundle Unit::unit) M (\fun (x: M.Carrier) => x) := \fun (y: Carrier Unit::unit) => \refl(y);
  }
}
\module Consumer(S: \Set) {
  \import {
    @Base[R := S] \as B,
    @Wrapper[R := S] \as W,
  };
  \module At(M: @B.Bundle) {
    \import {
      @W.At[M := M] \as A,
      @B.Take[B := @A.bundle @W.Unit::unit] \as Taken,
    };
    \definition proof: _ := @A.proof;
  }
}
```

## Specialized bundles retain argument checks

Each bundle's space matches the type in the module environment that generated it.

```toml case
id = "specialized-bundles-retain-argument-checks"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Base(R: \Set) {
  \definition Space[V: \Set]: \Set := R -> V;
  \structure Bundle := { Carrier: \Set, space: Space Carrier };
  \definition Hom[V, W: \Set][source: Space V][target: Space W]: \Set := V -> W;
  \definition Maps[A, B: Bundle]: \Set :=
    Hom A.Carrier B.Carrier A.space B.space;
  \module Free(S: \Set, seed: S) {
    \definition space: Space S := \fun (r: R) => seed;
    \definition bundle: Bundle := Bundle { Carrier := S, space := space };
  }
}
\module NativeTypes {
  \inductive Unit: \Set := | unit: Unit;
  \inductive Two: \Set := | left: Two | right: Two;
}
\module Native {
  \import {
    @NativeTypes[] \as Inputs,
    @Base[R := @Inputs.Unit] \as B,
    @B.Free[S := @Inputs.Unit, seed := @Inputs.Unit::unit] \as F,
    @Base[R := @Inputs.Two] \as Other,
    @Other.Free[S := @Inputs.Unit, seed := @Inputs.Unit::unit] \as G,
  };
  \definition Unit: \Set := @Inputs.Unit;
  \definition Two: \Set := @Inputs.Two;
  \definition identity: @B.Maps @F.bundle @F.bundle := \fun (x: Unit) => x;
  \definition otherIdentity: @Other.Maps @G.bundle @G.bundle := \fun (x: Unit) => x;
}
```

## Mixing bundles from different environments

A bundle generated over Unit is passed to Maps over Two.

```toml case
id = "specialized-bundle-guards-reject-a-different-ambient-type"
scope = "package"
expect = "reject"
```

```ref file=src/root.ref
\module Base(R: \Set) {
  \definition Space[V: \Set]: \Set := R -> V;
  \structure Bundle := { Carrier: \Set, space: Space Carrier };
  \definition Hom[V, W: \Set][source: Space V][target: Space W]: \Set := V -> W;
  \definition Maps[A, B: Bundle]: \Set :=
    Hom A.Carrier B.Carrier A.space B.space;
}
\module NativeTypes {
  \inductive Unit: \Set := | unit: Unit;
  \inductive Two: \Set := | left: Two | right: Two;
}
\module Native {
  \import {
    @NativeTypes[] \as Inputs,
    @Base[R := @Inputs.Unit] \as B,
    @Base[R := @Inputs.Two] \as Other,
  };
  \definition Unit: \Set := @Inputs.Unit;
  \definition Two: \Set := @Inputs.Two;
  \definition bundle: @B.Bundle := @B.Bundle {
    Carrier := Unit, space := \fun (x: Unit) => x,
  };
  \definition wrong: @Other.Maps bundle bundle := \fun (x: Unit) => x;
}
```

## Transitive dependencies between children

Derived reaches Basic through Specification, and the returned value has the same nominal token type.

```toml case
id = "nested-namespaces-follow-module-dependency-order"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Parent {
  \inductive Token: \VType := | token: Token;
  \module Basic {
    \definition token: Token := Token::token;
  }
  \module Law {
    \module Specification {
      \import { @Basic[] \as B };
      \definition token: Token := @B.token;
    }
  }
  \module Operation {
    \module Derived {
      \import { @Law[].Specification[] \as S };
      \definition token: Token := @S.token;
    }
  }
}
\module Consumer {
  \import {
    @Parent[] \as P,
    @P.Operation[].Derived[] \as D,
  };
  \check @D.token: @P.Token;
  \definition tokenMatches: @D.token^ = @P.Token^::token := \refl(@P.Token^::token);
}
```

## Child arguments depending on parent imports

A record value imported by the parent can be passed as a child argument and its fields used.

```toml case
id = "nested-module-arguments-specialize-parent-imported-types"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Top(A: \Set) {
  \structure T: \Set := { x: A };
}
\module Parent(A: \Set) {
  \import { @Top[A := A] \as Base };
  \module Child(value: @Base.T) {
    \definition get: A := value.x;
  }
}
\module TestTypes {
  \inductive Point: \Set := | point: Point;
}
\module Test {
  \import {
    @TestTypes[] \as Inputs,
    @Top[A := @Inputs.Point] \as Top,
    @Parent[A := @Inputs.Point].Child[value := @Top.T { x := @Inputs.Point::point }] \as C,
  };
  \definition Point: \Set := @Inputs.Point;
  \definition x: @Top.T := @Top.T { x := Point::point };
  \definition result: @C.get = Point::point := \refl(Point::point);
}
```

## Closed imports preserve identity alongside local functions

Local arguments to a term definition can vary independently of a closed import's identity function.

```toml case
id = "closed-imports-preserve-identity-after-local-instantiation"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Template(V: \Set) {
  \definition Carrier: \Set := V;
  \module Universal(U: \Set) {
    \definition Map: \Set := Carrier -> U;
  }
}
\module Consumer(A: \Set) {
  \import {
    @Template[V := A] \as Closed,
    @Closed.Universal[U := @Closed.Carrier] \as Universal,
  };
  \definition family[x: A]: \Set := A;
  \definition local[x: A]: \Set := family x;
  \definition identity: @Universal.Map := \fun (x: A) => x;
  \definition law[x: A]: identity x = x := \refl(x);
}
```

## Nested Carrier aliases

Source and Target values specialized from the same Carrier remain usable as the same type through aliases.

```toml case
id = "carrier-aliases-keep-their-identity-across-nested-specializations"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Types(A: \Set) {
  \structure T: \Set := { x: A };
}
\module Pair(A, B: \Set) {
  \structure P: \Set := { first: A, second: B };
}
\module Product(A, B: \Set) {
  \import {
    @Pair[A := A, B := B] \as P,
    @Types[A := @P.P] \as Top,
  };
  \definition Carrier: \Set := @P.P;
  \module Universal(X: \Set) {
    \import { @Types[A := X] \as Source };
    \definition Source: \Set := @Source.T;
    \definition Target: \Set := @Top.T;
    \definition identity[source: Source] [target: Target]: X -> Carrier -> \Prop := \fun (x: X) (y: Carrier) => source.x = x;
  }
}
\module PairModelTypes {
  \inductive Item: \Set := | zero: Item;
}
\module PairModel {
  \import {
    @PairModelTypes[] \as Inputs,
    @Product[A := @Inputs.Item, B := @Inputs.Item] \as Product,
  };
  \definition Item: \Set := @Inputs.Item;
  \definition Carrier: \Set := @Product.Carrier;
  \module Functions(A: \Set) {
    \import { @Product.Universal[X := A] \as Into };
    \definition Source: \Set := @Into.Source;
    \definition Target: \Set := @Into.Target;
    \definition apply[source: Source] [target: Target]: A -> Carrier -> \Prop := @Into.identity source target;
  }
}
\module Consumer {
  \import {
    @PairModel[] \as PairModel,
    @PairModel.Functions[A := @PairModel.Carrier] \as Functions,
  };
  \definition same[x: @Functions.Source]: @Functions.Target := x;
}
```

## Type arguments after recursive binders

The successor branch's type argument corresponds to the n bound in that branch.

```toml case
id = "indexed-constructors-check-module-types-after-recursive-binders"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Natural {
  \inductive Nat: \Set := | zero: Nat | successor: Nat -> Nat;
}
\module Construction {
  \import { @Natural[] \as Nat };
  \structure Data[n: @Nat.Nat]: \Set := { value: @Nat.Nat };
  \definition Map[n: @Nat.Nat]: \Set := Data[n];
  \inductive Stage: \forall (n: @Nat.Nat) -> \Set :=
    | zero: Map @Nat.Nat::zero -> Stage @Nat.Nat::zero
  | successor: \forall (n: @Nat.Nat) -> Stage n ->
    Map (@Nat.Nat::successor n) -> Stage (@Nat.Nat::successor n);
  \definition current: \forall (n: @Nat.Nat) -> Stage n -> Map n :=
    \induction (n: @Nat.Nat)(stage: Stage n) \return Map n \with {
    | zero: \fun (g: Map @Nat.Nat::zero) => g
    | successor: \fun (n: @Nat.Nat)(stage: Stage n)(before: Map n)
    (g: Map (@Nat.Nat::successor n)) => g
  };
}
```

## Re-exporting dependent families

Direct references and references through Outer return the same Carrier for the same n and point.

```toml case
id = "reexported-dependent-families-compose-enclosing-arguments"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Numbers {
  \inductive N: \VType := | zero: N | succ: N -> N;
}
\module Indexed {
  \import { @Numbers[] \as Nums };
  \module Source(n: @Nums.N^) {
    \definition Index: \Set := \Cast[@Nums.N^] ({ i: @Nums.N^ \where i = n });
    \structure Family := { Carrier: Index -> \Set };
    \definition slot[i: Index]: \Set := @Nums.N^;
    \definition family: Family := Family { Carrier := slot };
  }
  \module Outer(n: @Nums.N^) {
    \import { @Source[n := n] \as Source };
    \definition family: @Source.Family := @Source.family;
  }
  \module Constants {
    \definition one: @Nums.N^ := @Nums.N^::succ @Nums.N^::zero;
  }
  \module Consumer {
    \import {
      @Constants[] \as V,
      @Source[n := @V.one] \as Source,
      @Outer[n := @V.one] \as Outer,
    };
    \definition one: @Nums.N^ := @V.one;
    \definition point: @Source.Index := \into[@Nums.N^](one, { i: @Nums.N^ \where i = one }) \by { \refl(one) };
    \definition Direct: \Set := @Source.family.Carrier point;
    \definition direct: Direct := one;
    \definition Reexported: \Set := @Outer.family.Carrier point;
    \definition reexported: Reexported := one;
  }
}
```

## Inline structure / valid

Argument x is a value of the specified A, so the generated structure's fields are available.

```toml case
id = "inline-structure-valid"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Shapes {
  \structure Packed := { A: \Set, value: A };
}
\module Factory {
  \import { @Shapes[] \as Shapes };
  \definition packed[A: \Set][x: A]: @Shapes.Packed := @Shapes.Packed { A := A, value := x };
}
\module Client {
  \import {
    @Shapes[] \as Shapes,
    @Factory[] \as F,
  };
  \inductive Unit: \Set := | unit: Unit;
  \definition make[A: \Set][x: A]: @Shapes.Packed :=
    @F.packed A x;
  \definition packed: @Shapes.Packed :=
    @F.packed Unit Unit::unit;
  \definition value: Unit := packed.value;
  \definition law: value = Unit::unit := \refl(value);
}
```

## Inline structure / invalid

A set sort is passed where a Unit value is required.

```toml case
id = "inline-structure-invalid"
scope = "package"
expect = "reject"
```

```ref file=src/root.ref
\module Shapes {
  \structure Packed := { A: \Set, value: A };
}
\module Factory {
  \import { @Shapes[] \as Shapes };
  \definition packed[A: \Set][x: A]: @Shapes.Packed := @Shapes.Packed { A := A, value := x };
}
\module Client {
  \import {
    @Shapes[] \as Shapes,
    @Factory[] \as F,
  };
  \inductive Unit: \Set := | unit: Unit;
  \definition make[A: \Set][x: A]: @Shapes.Packed :=
    @F.packed A x;
  \definition packed: @Shapes.Packed :=
    @F.packed Unit \Set;
  \definition value: Unit := packed.value;
  \definition law: value = Unit::unit := \refl(value);
}
```

## Module arguments must have the declared type

A value of B is passed to a module requiring a value of A.

```toml case
id = "direct-module-argument-type-mismatch"
scope = "package"
expect = "reject"
```

```ref file=src/root.ref
\module Family(A: \Set, B: \Set) {
  \module At(x: A) {
    \definition value: A := x;
  }
  \module Bad(y: B) {
    \import { @At[x := y] \as Chosen };
    \definition invalid: A := @Chosen.value;
  }
}
```

## Proof argument types depend on the selected module

An equality between y and itself is passed where equality between y and x is required.

```toml case
id = "direct-module-proof-argument-mismatch"
scope = "package"
expect = "reject"
```

```ref file=src/root.ref
\module Family(A: \Set) {
  \module At(x: A) {
    \definition value[y: A][proof: y = x]: A := y;
  }
  \module Bad(x: A) {
    \import { @At[x := x] \as Chosen };
    \definition invalid[y: A]: A := @Chosen.value y (\refl(y));
  }
}
```

## Imported Program datatypes and reflections agree

A named import specializes a Program datatype. Its constructor and the reflection of that constructor agree on the parameter.

```toml case
id = "temporary-program-datatypes-and-reflections-agree"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module DirectReflection {
  \inductive Unit: \VType := | unit: Unit;
  \module Family(A: \VType) {
    \inductive Box: \VType := | box: A -> Box;
  }
  \module Use(A: \VType) {
    \import { @Family[A := A] \as F };
    \definition make[x: A]: \F(@F.Box) := \return @F.Box::box x;
    \definition reflected[x: A^]: @F.Box^ := make^ x;
  }
}
```

## Imported computations accept case branch binders

A branch passes its locally bound value to an imported computation.

```toml case
id = "temporary-modules-preserve-case-branch-binders"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module BranchInstantiation {
  \inductive Unit: \VType := | unit: Unit;
  \inductive Box: \VType := | box: Unit -> Box;
  \module Value {
    \definition value[x: Unit]: \F(Unit) := \return x;
  }
  \module Cases {
    \import { @Value[] \as V };
    \definition get[x: Box]: \F(Unit) := \match x \in Box \with {
      | box y : @V.value y
    };
  }
}
```

## Imported constructors accept inferred lambda binders

The type of an imported constructor's term argument can depend on an inferred lambda binder.

```toml case
id = "temporary-modules-follow-inferred-lambda-binders"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module LambdaInstantiation {
  \module Family {
    \inductive Box[A: \Set]: \Set := | box: A -> Box;
  }
  \module Client {
    \import { @Family[] \as F };
    \definition make: \forall (A: \Set) -> A -> @F.Box[A] :=
      \fun (A: _) (x: _) => @F.Box[A]::box x;
  }
}
```
