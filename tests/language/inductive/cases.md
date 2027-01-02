# Inductive types and elimination

## Inductive motive large elimination

The inductive motive requires forbidden elimination into a large sort.

```toml case
id = "inductive-motive-large-elimination"
scope = "module"
expect = "reject"
name = "LargeElimination"
```

```ref
\inductive Either: \Prop := | left: Either | right: Either;
\definition invalid: Either -> \Prop :=
  \induction (p: Either) \return \Prop \with {
    | left: Either
    | right: Either
  };
```

## Inductive motive telescope

The motive's argument list does not match the inductive type's indices.

```toml case
id = "inductive-motive-telescope"
scope = "module"
expect = "reject"
name = "MotiveTelescope"
```

```ref
\inductive Nat: \Set := | zero: Nat | succ: Nat -> Nat;
\inductive Family: \forall (n: Nat) -> \Set := | leaf: \forall (n: Nat) -> Family n;
\definition invalid: Family Nat::zero -> \Prop :=
  \induction (value: Family Nat::zero) \return \Prop \with {
    | leaf: \fun (n: Nat) => n = n
  };
```

## Inductive construction and constructor application

Inductive constructors and recursor arguments correspond.

```toml case
id = "inductive-construction-and-application"
scope = "module"
expect = "accept"
name = "Ind"
```

```ref
\inductive Unit: \Set :=
| unit: Unit
;

\inductive Bool: \Set :=
| true: Bool
| false: Bool
;

\inductive Nat: \Set :=
| zero: Nat
| succ: Nat -> Nat
;

\definition one: Nat := Nat::succ Nat::zero;
\definition two: Nat := Nat::succ (Nat::succ Nat::zero);
```

## Local parameter arguments

Substitution of inductive arguments distinguishes different local variables.

```toml case
id = "local-parameter-arguments"
scope = "module"
expect = "accept"
name = "LocalParameterArguments"
parameters = '''A: \Set(0)'''
```

```ref
\inductive Tagged[first: A, second: A]: \Set(0) :=
| tag: Tagged
;

\definition local_constructor:
    \forall (x: A) -> \forall (y: A) -> Tagged[x, y] :=
    \fun (x: A) => \fun (y: A) => Tagged[x, y]::tag;

\definition swapped_constructor:
    \forall (x: A) -> \forall (y: A) -> Tagged[y, x] :=
    \fun (x: A) => \fun (y: A) => Tagged[y, x]::tag;
```

## Natural number

Natural-number constructors and primitive recursion can be expressed.

```toml case
id = "natural-number"
scope = "module"
expect = "accept"
name = "nat"
```

```ref
\inductive Nat: \Set :=
| zero: Nat
| succ: Nat -> Nat
;

\infer \induction (x: Nat) \return Nat \with { | zero: Nat::zero | succ: \fun (n: _) (ih: _) => Nat::succ ih } ;

\definition copy: Nat -> Nat :=
  \induction (n: Nat) \return Nat \with {
  | succ : \fun (k: Nat) => \fun (ih: Nat) => Nat::succ ih
  | zero : Nat::zero
  };
\normalize copy (Nat::succ Nat::zero);

\definition selfEqual: \forall (n: Nat) -> n = n :=
  \induction (n: Nat) \return n = n \with {
  | succ : \fun (k: Nat) => \fun (ih: k = k) => \refl(Nat::succ k)
  | zero : \refl(Nat::zero)
  };
```

## Nested parameters

Passing the same inductive type as a parameter is distinguished from a recursive field.

```toml case
id = "nested-parameters"
scope = "module"
expect = "accept"
name = "NestedParameters"
```

```ref
\inductive Unit: \VType := | unit: Unit;
\inductive Pair[A, B: \VType]: \VType := | pair: A -> B -> Pair;
\definition first: \forall (A, B: \Set) -> Pair^[A, B] -> A :=
  \fun (A, B: \Set) => \induction (p: Pair^[A, B]) \return A \with {
    | pair : \fun (a: A) => \fun (b: B) => a
  };
\definition inner: Pair[Unit, Unit] := Pair[Unit, Unit]::pair Unit::unit Unit::unit;
\definition outer: Pair[Pair[Unit, Unit], Unit] := Pair[Pair[Unit, Unit], Unit]::pair inner Unit::unit;
\definition nestedProjection: first Pair^[Unit^, Unit^] Unit^ outer^ = inner^ := \refl(inner^);
\definition directElimination:
  \induction (p: Pair^[Pair^[Unit^, Unit^], Unit^]) \return Pair^[Unit^, Unit^] \with {
    | pair: \fun (p: Pair^[Unit^, Unit^]) => \fun (u: Unit^) => p
  } outer^ = inner^ := \refl(inner^);
\definition callback: Unit^ -> Pair^[Unit^, Unit^] := \fun (u: Unit^) => inner^;
\definition functionParameter:
  first (Unit^ -> Pair^[Unit^, Unit^]) Unit^
    (Pair^[Unit^ -> Pair^[Unit^, Unit^], Unit^]::pair callback Unit^::unit) Unit^::unit = inner^ := \refl(inner^);

\inductive Count: \Set := | zero: Count | succ: Count -> Count;
\inductive List[A: \Set]: \Set := | nil: List | cons: A -> List -> List;
\definition length: \forall (A: \Set) -> List[A] -> Count :=
  \fun (A: \Set) => \induction (xs: List[A]) \return Count \with {
    | nil: Count::zero
    | cons: \fun (head: A) => \fun (tail: List[A]) => \fun (ih: Count) => Count::succ ih
  };
\definition singleton: List[Unit^] := List[Unit^]::cons Unit^::unit List[Unit^]::nil;
\definition nested: List[List[Unit^]] := List[List[Unit^]]::cons singleton List[List[Unit^]]::nil;
\definition nestedLength: length List[Unit^] nested = Count::succ Count::zero := \refl(Count::succ Count::zero);
\definition directLength:
  \induction (xs: List[List[Unit^]]) \return Count \with {
    | nil: Count::zero
    | cons: \fun (head: List[Unit^]) => \fun (tail: List[List[Unit^]]) => \fun (ih: Count) => Count::succ ih
  }
    nested = Count::succ Count::zero := \refl(Count::succ Count::zero);

/* Genuine recursion under a function domain still receives its hypothesis. */
\inductive Tree[A: \Set]: \Set := | leaf: A -> Tree | node: (Unit^ -> Tree) -> Tree;
\definition depth: \forall (A: \Set) -> Tree[A] -> Count :=
  \fun (A: \Set) => \induction (t: Tree[A]) \return Count \with {
    | leaf: \fun (a: A) => Count::zero
    | node: \fun (children: Unit^ -> Tree[A]) => \fun (ih: Unit^ -> Count) => Count::succ (ih Unit^::unit)
  };
\definition payload: Tree[Unit^] := Tree[Unit^]::leaf Unit^::unit;
\definition nestedTree: Tree[Tree[Unit^]] := Tree[Tree[Unit^]]::node
  (\fun (u: Unit^) => Tree[Tree[Unit^]]::leaf payload);
\definition nestedDepth: depth Tree[Unit^] nestedTree = Count::succ Count::zero := \refl(Count::succ Count::zero);
```

## Open motives

An inductive type can be eliminated with a motive depending on local variables.

```toml case
id = "open-motives"
scope = "module"
expect = "accept"
name = "OpenMotives"
```

```ref
\inductive Nat: \Set := | zero: Nat | succ: Nat -> Nat;

\definition proposition: Nat -> \Prop :=
  \induction (n: Nat) \return \Prop \with {
    | zero: Nat::zero = Nat::zero
    | succ: \fun (n: _) (previous: \Prop) => previous
  };
\definition propositionStep: proposition (Nat::succ Nat::zero) := \refl(Nat::zero);

\definition predicate[Q: \Prop]: Nat -> Nat -> \Prop :=
  \induction (n: Nat) \return Nat -> \Prop \with {
    | zero: \fun (m: _) => Q
    | succ: \fun (n: _) (previous: Nat -> \Prop) (m: _) => previous m
  };
\definition captured: predicate (Nat::zero = Nat::zero) (Nat::succ Nat::zero) Nat::zero :=
  \refl(Nat::zero);

\inductive Family[A: \Set]: \forall (x: A) -> \Set :=
  | leaf: \forall (x: A) -> Family x
  | next: \forall (x: A) -> Family x -> Family x;
\definition indexed[A: \Set]: \forall (x: A) -> Family[A] x -> \Prop :=
  \induction (x: A) (value: Family[A] x) \return \Prop \with {
    | leaf: \fun (x: _) => x = x
    | next: \fun (x: _) (value: _) (previous: \Prop) => previous
  };
\definition indexedStep: indexed Nat Nat::zero
  (Family[Nat]::next Nat::zero (Family[Nat]::leaf Nat::zero)) := \refl(Nat::zero);
\definition indexedIdentity[A: \Set]: \forall (x: A) -> Family[A] x -> Family[A] x :=
  \induction (x: A) (value: Family[A] x) \return Family[A] x \with {
    | leaf: \fun (x: _) => Family[A]::leaf x
    | next: \fun (x: _) (value: _) (previous: _) => Family[A]::next x previous
  };
\definition indexedEquality: indexedIdentity Nat Nat::zero (Family[Nat]::leaf Nat::zero) =
  Family[Nat]::leaf Nat::zero := \refl(Family[Nat]::leaf Nat::zero);

\inductive Tree: \Set := | leaf: Nat -> Tree | node: (Nat -> Tree) -> Tree;
\definition higherOrder: Tree -> Nat -> \Prop :=
  \induction (tree: Tree) \return Nat -> \Prop \with {
    | leaf: \fun (n: _) (m: _) => n = m
    | node: \fun (children: _) (previous: Nat -> Nat -> \Prop) (m: _) => previous m m
  };
\definition higherOrderStep: higherOrder (Tree::node (\fun (n: Nat) => Tree::leaf n)) Nat::zero :=
  \refl(Nat::zero);
```

## Parametrized inductive

Parameterized inductive types can be instantiated.

```toml case
id = "parametrized-inductive"
scope = "module"
expect = "accept"
parameters = '''B: \Set'''
```

```ref
\inductive T[A: \Set]: \Set :=
| w: A -> T
;

\check T[B]::w: B -> T[B];
```

## Structure motive

An inductive type can be eliminated with a structure-returning motive.

```toml case
id = "structure-motive"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module M {
  \inductive Nat: \Set := | zero: Nat | succ: Nat -> Nat;
  \structure Bundle := { Carrier: \Set, point: Carrier };
  \definition point[n: Nat]: Nat := n;
  \definition term[n: Nat]: Bundle := Bundle { Carrier := Nat, point := point n };
  \definition Property[B: Bundle]: \Prop := B.point = B.point;
  \definition proof: \forall (n: Nat) -> Property (term n) :=
    \induction (n: Nat) \return Property (term n) \with {
      | zero: \refl(Nat::zero)
      | succ: \fun (n: Nat)(before: _) => \refl(Nat::succ n)
    };
}
```

## Boolean elimination

The Boolean eliminator handles both constructors and reduces to the selected branch.

```toml case
id = "boolean-elimination"
scope = "module"
expect = "accept"
name = "BooleanElimination"
```

```ref
\inductive Bool: \Set := | true: Bool | false: Bool;
\definition identity: Bool -> Bool :=
  \induction (value: Bool) \return Bool \with {
    | true: Bool::true
    | false: Bool::false
  };
\definition onTrue: identity Bool::true = Bool::true := \refl(Bool::true);
\definition onFalse: identity Bool::false = Bool::false := \refl(Bool::false);
```

## Parameterized pair elimination

Primitive recursion correctly substitutes multiple local parameters.

```toml case
id = "parameterized-pair-elimination"
scope = "module"
expect = "accept"
name = "PairElimination"
```

```ref
\inductive Pair[A, B: \Set]: \Set :=
| pair: A -> B -> Pair
;

\definition first:
  \forall (A, B: \Set) -> Pair[A, B] -> A :=
  \fun (A, B: \Set) => \fun (p: Pair[A, B]) =>
    \induction (q: Pair[A, B]) \return A \with {
      | pair: \fun (a: A) => \fun (b: B) => a
    }
      p;

\definition second:
  \forall (A, B: \Set) -> Pair[A, B] -> B :=
  \fun (A, B: \Set) => \fun (p: Pair[A, B]) =>
    \induction (q: Pair[A, B]) \return B \with {
      | pair: \fun (a: A) => \fun (b: B) => b
    }
      p;
```


## Constant motives preserve index and parameter scopes

Inductive types with parameters and indices can also be eliminated by a match returning the type of an outer variable or constant.

```toml case
id = "constant-motives-preserve-index-and-parameter-scopes"
scope = "module"
expect = "accept"
name = "Scoped"
parameters = '''A: \Set, a: A'''
```

```ref
\inductive Family[B: \Set]: \forall (x: B) -> \Set :=
  | member: \forall (x: B) -> Family x;
\definition value[x: A] [h: Family[A] x]: A :=
  \match h \in Family \return A \with { | member y: y };
\definition same[x: A] [h: Family[A] x]: x = x :=
  \match h \in Family \return x = x \with { | member y: \refl(x) };
\definition dependent[x: A] [h: Family[A] x]: Family[A] x :=
  \match h \in Family
\return (\fun (y: A) (_: Family[A] y) => Family[A] y)
\with { | member y: Family[A]::member y };
\definition computes: value a (Family[A]::member a) = a := \refl(a);
\definition function[x: A] [h: Family[A] x]: A -> A :=
  \match h \in Family \return A -> A \with {
  | member y: \fun (z: A) => z
};
\definition functionComputes:
  function a (Family[A]::member a) a = a := \refl(a);
\inductive Witness[B: \Set]: \forall (x, y: B) -> \Set :=
  | witness: \forall (x, y: B) -> Witness x y;
\definition witnessValue[x, y: A] [h: Witness[A] x y]: A :=
  \match h \in Witness \return A \with { | witness y q: y };
\definition witnessComputes:
  witnessValue a a (Witness[A]::witness a a) = a :=
  \refl(a);
\inductive Pair[B, C: \Set]: \Set := | pair: B -> C -> Pair;
\definition first [p: Pair[A, A]]: A :=
  \match p \in Pair \return A \with { | pair x y: x };
\definition firstComputes: first (Pair[A, A]::pair a a) = a := \refl(a);
```

## Constant return types check every branch

Only one branch returns a value whose type differs from the declared result type.

```toml case
id = "constant-return-types-check-every-branch"
scope = "module"
expect = "reject"
parameters = '''A, B: \Set, a: A, b: B'''
```

```ref
\inductive Choice: \Set := | left: Choice | right: Choice;
\definition choose[c: Choice]: A :=
  \match c \in Choice \return A \with { | left: a | right: b };
```

## Recursive fields under powerset

Recursive fields must reduce to an application of the declared inductive type, possibly under ordinary dependent products whose domains do not contain the inductive type. A powerset of the recursive type is outside this supported grammar; permitting it would encode every subset of the carrier as an element of the carrier and admit a diagonal contradiction.

```toml case
id = "powerset-recursive-field"
scope = "module"
expect = "reject"
name = "PowerSetRecursiveField"
```

```ref
\inductive D: \Set(0) := | mk: \Pow (D) -> D;
```

## Elimination into a smaller Set universe

A predicative Set-valued inductive can return a Set-valued motive at any level. This tree stores a small set and has one recursive child per element. Its depth function follows the selected child, and both constructor equations hold definitionally.

```toml case
id = "downward-set-elimination"
scope = "module"
expect = "accept"
name = "DownwardElimination"
```

```ref
\inductive Nat: \Set(0) := | zero: Nat | succ: Nat -> Nat;
\inductive Tree: \Set(1) :=
  | leaf: Tree
  | node: \forall (A: \Set(0)) -> A -> (A -> Tree) -> Tree;
\definition depth: Tree -> Nat :=
  \induction (t: Tree) \return Nat \with {
    | leaf: Nat::zero
    | node: \fun (A: \Set(0)) (a: A) (children: A -> Tree) (ih: A -> Nat) => Nat::succ (ih a)
  };
\definition leafEquation: depth Tree::leaf = Nat::zero := \refl(Nat::zero);
\definition nodeEquation[A: \Set(0)] [a: A] [children: A -> Tree]:
  depth (Tree::node A a children) = Nat::succ (depth (children a)) :=
    \refl(Nat::succ (depth (children a)));
```

## Constructor universe remains bounded

The elimination rule does not permit a small inductive carrier to store data from a larger universe. The constructor below would store an arbitrary small set in an element of a small carrier, so its declaration remains invalid.

```toml case
id = "constructor-universe-bound"
scope = "module"
expect = "reject"
name = "ConstructorUniverseBound"
```

```ref
\inductive Small: \Set(0) := | pack: \forall (A: \Set(0)) -> Small;
```

## Set-valued data supports kind-valued elimination

The result may be a type even when the inductive has several constructors.

```toml case
id = "set-kind-motive-with-two-constructors"
scope = "module"
expect = "accept"
name = "KindMotive"
```

```ref
\inductive Bit: \Set := | zero: Bit | one: Bit;
\inductive Unit: \Set := | unit: Unit;
\definition carrier[b: Bit]: \Set :=
  \match b \in Bit \return \Set \with { | zero: Unit | one: Bit };
\check Unit::unit: carrier Bit::zero;
\check Bit::one: carrier Bit::one;
```

## Propositional singleton does not change allowed elimination sorts

This is a deliberate calculus restriction, not merely a temporary implementation limitation. An inductive source of sort `Prop` may eliminate only into `Prop`. Do not introduce a singleton-elimination exception, including one based on a single constructor, absence of recursive fields, or proof-only constructor arguments (as in Coq). Do not introduce an exception for empty propositions either. The policy also applies to kind-valued motives: `PropKind` is not `Prop`.

These regressions protect the elimination boundary without requiring a full derivation of a contradiction. A constructor without fields does not grant a proposition a data-valued eliminator.

```toml case
id = "prop-singleton-to-set-kind-rejected"
scope = "module"
expect = "reject"
name = "PropSingletonSort"
```

```ref
\inductive Witness: \Prop := | witness: Witness;
\inductive Unit: \Set := | unit: Unit;
\definition carrier[w: Witness]: \Set :=
  \match w \in Witness \return \Set \with { | witness: Unit };
```

## A proposition cannot have a proposition-valued type projection

Even returning a fixed proposition with no dependency on the constructor payload requires a `PropKind` motive, which is forbidden for a `Prop` source.

```toml case
id = "prop-singleton-to-prop-kind-rejected"
scope = "module"
expect = "reject"
name = "PropSingletonKind"
```

```ref
\inductive Witness: \Prop := | witness: Witness;
\definition result[P: \Prop][w: Witness]: \Prop :=
  \match w \in Witness \return \Prop \with { | witness: P };
```

## Proof-only constructor fields do not grant elimination into Set

The constructor only takes a proof of an already fixed proposition. The data result is constant. Neither property creates an exception to the elimination rule.

```toml case
id = "prop-proof-only-to-set-rejected"
scope = "module"
expect = "reject"
name = "PropProofOnlySet"
```

```ref
\inductive Unit: \Set := | unit: Unit;
\inductive Witness[P: \Prop]: \Prop := | witness: P -> Witness;
\definition result[P: \Prop][w: Witness[P]]: Unit :=
  \match w \in Witness \return Unit \with { | witness proof: Unit::unit };
```

## Proof-only constructor fields do not grant elimination into SetKind

A singleton with only proof fields cannot select a set, including a constant set.

```toml case
id = "prop-proof-only-to-set-kind-rejected"
scope = "module"
expect = "reject"
name = "PropProofOnlySetKind"
```

```ref
\inductive Unit: \Set := | unit: Unit;
\inductive Witness[P: \Prop]: \Prop := | witness: P -> Witness;
\definition result[P: \Prop][w: Witness[P]]: \Set :=
  \match w \in Witness \return \Set \with { | witness proof: Unit };
```

## Proof-only constructor fields do not grant elimination into PropKind

A proof of a proposition and a proposition itself have different sorts. The source sort, not the constructor field sort, controls elimination.

```toml case
id = "prop-proof-only-to-prop-kind-rejected"
scope = "module"
expect = "reject"
name = "PropProofOnlyPropKind"
```

```ref
\inductive Witness[P: \Prop]: \Prop := | witness: P -> Witness;
\definition result[P: \Prop][w: Witness[P]]: \Prop :=
  \match w \in Witness \return \Prop \with { | witness proof: P };
```

## Proof-only constructor fields can eliminate into Prop

The same inductive declaration is valid, and its ordinary propositional elimination remains valid.

```toml case
id = "prop-proof-only-to-prop-accepted"
scope = "module"
expect = "accept"
name = "PropProofOnlyProp"
```

```ref
\inductive Witness[P: \Prop]: \Prop := | witness: P -> Witness;
\definition result[P: \Prop][w: Witness[P]]: P :=
  \match w \in Witness \return P \with { | witness proof: proof };
```

## A proposition-valued field does not grant PropKind elimination

The historical inconsistency involved elimination from a proposition containing a proposition-valued field. Guard the relevant sort boundary directly: even a constant motive result independent of the stored proposition must be rejected. The declaration itself is not the error, and this test does not establish or use a contradiction.

```toml case
id = "prop-proposition-field-to-prop-kind-rejected"
scope = "module"
expect = "reject"
name = "PropPropositionField"
```

```ref
\inductive Witness: \Prop := | witness: \forall (Q: \Prop) -> Witness;
\definition result[P: \Prop][w: Witness]: \Prop :=
  \match w \in Witness \return \Prop \with { | witness q: P };
```

## Empty propositions do not grant an exception either

The same elimination restriction applies when there are no constructors.

```toml case
id = "prop-empty-to-set-rejected"
scope = "module"
expect = "reject"
name = "PropEmptySet"
```

```ref
\inductive Empty: \Prop := ;
\inductive Unit: \Set := | unit: Unit;
\definition result[e: Empty]: Unit := \match e \in Empty \return Unit \with {};
```
