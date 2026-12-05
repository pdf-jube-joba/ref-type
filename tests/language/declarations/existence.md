# Existential structure bundles

## Existence escaping proposition

A proof of the existential witness's proposition is used as a proof of an arbitrary different proposition P.

```toml case
id = "existence-escaping-proposition"
scope = "module"
expect = "reject"
name = "EscapingExistentialProposition"
```

```ref
\structure Proof := { P: \Prop, proof: P, };
\definition escape[e: \exists Proof]: \forall(P: \Prop) -> P :=
  \fun(P: \Prop) => \take(r: Proof) => r.proof \by { e };
```

## Existence escaping type

Elimination of an existential proposition attempts to extract a set.

```toml case
id = "existence-escaping-type"
scope = "module"
expect = "reject"
name = "EscapingExistentialType"
```

```ref
\structure Relation := { A: \Set, R: A -> A -> \Prop, };
\definition escape[e: \exists Relation]: \Set :=
  \take(r: Relation) => r.A \by { e };
```

## Correspondences

A structure with matching fields and laws can be constructed.

```toml case
id = "correspondences"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module BundleSignatures {
\structure Correspondence := {
  T: \VType,
  program: T,
  specification: T^,
  coherence: program^ = specification,
};


}
\module Source(A: \VType) {
  \import { @BundleSignatures[] \as Signatures };
  \definition helper: A ~> \F(A) := \cfun(x: A) => \return x;
  \definition identity: @Signatures.Correspondence := @Signatures.Correspondence {
    T := \U(A ~> \F(A)), program := \thunk(helper),
    specification := \fun(x: A^) => x, coherence := \refl(helper^),
  };
  \definition thunked: @Signatures.Correspondence := identity;
}
\module ConsumerTypes {
  \inductive Unit: \VType := | unit: Unit;
}
\module Consumer {
  \import {
    @ConsumerTypes[] \as Inputs,
    @BundleSignatures[] \as Signatures,
    @Source[A := @Inputs.Unit] \as S,
  };
  \definition Unit: \VType := @Inputs.Unit;
  \definition copy: @S.identity.T := @S.identity.program;
  \definition thunked: @S.thunked.T := @S.thunked.program;
  \definition reflected: @S.identity.T^ := @S.identity.specification;
  \macro reflectedType() := @S.identity.T^;
  \definition fromMacro: reflectedType!{} := reflected;
  \check @S.identity.coherence: copy^ = reflected;
  \definition result: \F(Unit) := (\force copy) Unit::unit;
  \definition reflectedResult: result^ = @Inputs.Unit^::unit := \refl(@Inputs.Unit^::unit);
  \module FirstImplementation {
    \import { @Source[A := @Inputs.Unit] \as Nested };
    \definition value: @Signatures.Correspondence := @Nested.identity;
  }
  \module SecondImplementation {
    \import { @Source[A := @Inputs.Unit] \as Nested };
    \definition value: @Signatures.Correspondence := @Nested.identity;
  }
  \module Compared {
    \import {
      @FirstImplementation[] \as First,
      @SecondImplementation[] \as Second,
    };
    \definition first: @Signatures.Correspondence := @First.value;
    \definition second: @Signatures.Correspondence := @Second.value;
    \check first.coherence: first.program^ = second.specification;
  }
}
```

## Existence

A local existential witness can be used without escaping into the conclusion.

```toml case
id = "existence"
scope = "module"
expect = "accept"
name = "AssociatedExistence"
```

```ref
\inductive Unit: \Set := | unit: Unit;
\structure Relation := { A: \Set, R: A -> A -> \Prop, };
\definition Equality[A: \Set]: Relation := Relation {
  A := A,
  R := \fun(x, y: A) => x = y,
};
\definition existsRelation: \Prop := \exists(r: Relation);
\definition witness: existsRelation := \exact(Equality Unit, Relation);
\definition introduce[r: Relation]: existsRelation := \exact(r, Relation);
\definition keep: existsRelation -> existsRelation :=
  \fun(e: existsRelation) => \take(r: Relation) => \exact(r, Relation) \by { e };
\definition keepBlock: existsRelation -> existsRelation := \block {
  \fun(e: existsRelation) \then
  \takefrom r: Relation \by e \then
  \return \exact(r, Relation)
};

\structure Evidence[P: \Prop] := {
  A: \Set,
  a: A,
  proof: P,
};
\definition evidence: Evidence[Unit::unit = Unit::unit] :=
  Evidence[Unit::unit = Unit::unit] {
    A := Unit, a := Unit::unit, proof := \refl(Unit::unit),
  };
\definition extract[P: \Prop][e: \exists Evidence[P]]: P :=
  \take(r: Evidence[P]) => r.proof \by { e };
\definition extracted: Unit::unit = Unit::unit :=
  extract (Unit::unit = Unit::unit) (\exact(evidence, Evidence[Unit::unit = Unit::unit]));

\structure Nested[P: \Prop] := {
  inner: Evidence[P],
  relation: inner.A -> inner.A -> \Prop,
  reflexive: \forall(x: inner.A) -> relation x x,
};
\definition nested: Nested[Unit::unit = Unit::unit] := Nested[Unit::unit = Unit::unit] {
  inner := evidence,
  relation := \fun(x, y: Unit) => x = y,
  reflexive := \fun(x: Unit) => \refl(x),
};
\definition nestedWitness: \exists Nested[Unit::unit = Unit::unit] :=
  \exact(nested, Nested[Unit::unit = Unit::unit]);
\definition extractNested[P: \Prop][e: \exists Nested[P]]: P := \block {
  \takefrom r: Nested[P] \by e \then
  \return r.inner.proof
};
\definition extractInner[P: \Prop][e: \exists Nested[P]]: \exists Evidence[P] :=
  \take(r: Nested[P]) => \exact(r.inner, Evidence[P]) \by { e };
\definition extractedNested: Unit::unit = Unit::unit :=
  extractNested (Unit::unit = Unit::unit) nestedWitness;

\structure Empty := {};
\definition emptyWitness: \exists Empty := \exact(Empty {}, Empty);
\definition emptyElimination: \forall(P: \Prop) -> P -> \exists Empty -> P :=
  \fun(P: \Prop)(p: P)(e: \exists Empty) => \take(r: Empty) => p \by { e };

\structure Sorted: \Set := { value: Unit, };
\definition sortedWitness: \exists(s: Sorted) :=
  \exact(Sorted { value := Unit::unit, }, Sorted);
\definition sortedElimination: \exists Sorted -> Unit::unit = Unit::unit :=
  \fun(e: \exists Sorted) => \take(s: Sorted) => \refl(Unit::unit) \by { e };
```

