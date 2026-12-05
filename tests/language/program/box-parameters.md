# Box parameters and residual terms

## Boxes retain module type and value parameters

Terms blocked on input during Program reduction are reflected, and Logic beta reduction eliminates unnecessary inputs.
Parameters remaining in thunks inside return are reflected as well.

```toml case
id = "boxes-retain-module-parameters"
scope = "module"
parameters = 'A: \VType, a: A, x: \U(\F(A))'
expect = "accept"
```

```ref
\definition boxed: \Box[\F(A)] := \box[_](
  \bind y: A <- \force x \in \return a);
\definition result: \squash[_](boxed) = a^ := \refl(a^);
\definition delayed: \Box[\F(\U(\F(A)))] :=
  \box[_](\return (\thunk (\force x)));
\definition delayedResult: \squash[_](delayed) = x^ := \refl(x^);
\definition identity: \Box[A ~> \F(A)] :=
  \box[_](\cfun (v: A) => \return v);
\definition application:
  \squash[_](\boxapp(identity, \box[_](\return a))) = a^ := \refl(a^);
```

## Boxes retain definition arguments after instantiation

An ordinary definition takes a type and value to construct a Box.
Reflection and substitution agree before and after instantiation.

```toml case
id = "boxes-retain-definition-arguments"
scope = "module"
expect = "accept"
```

```ref
\inductive Bit: \VType := | zero: Bit | one: Bit;
\definition package[A: \VType][a: A][x: \U(\F(A))]: \Box[\F(A)] :=
  \box[_](\bind y: A <- \force x \in \return a);
\definition residual[A: \VType][a: A][x: \U(\F(A))]:
  \squash[_](package A a x) = a^ := \refl(a^);
\definition concrete:
  \squash[_](package Bit Bit::one (\thunk (\return Bit::zero))) = Bit^::one :=
  residual Bit Bit::one (\thunk (\return Bit::zero));
\definition reflected[A: \VType][a: A]: A^ :=
  \squash[_](\box[_](\return a));
\definition substituted: reflected Bit Bit::one = Bit^::one := \refl(Bit^::one);
```

## Boxes survive namespace instantiation

A module exposing a Box is instantiated with two values.

```toml case
id = "boxes-survive-namespace-instantiation"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Holder(A: \VType, boxed: \Box[\F(A)]) {
  \definition result: A^ := \squash[_](boxed);
}
\module Source(A: \VType, a: A, x: \U(\F(A))) {
  \import { @Holder[A := A, boxed := \box[\F(A)](\bind y: A <- \force x \in \return a)] \as Forward };
  \definition boxed: \Box[\F(A)] :=
    \box[_](\bind y: A <- \force x \in \return a);
  \definition result: \squash[_](boxed) = a^ := \refl(a^);
  \definition forwarded: @Forward.result = a^ := \refl(a^);
}
\module ConsumerTypes {
  \inductive Bit: \VType := | zero: Bit | one: Bit;
}
\module Consumer {
  \import {
    @ConsumerTypes[] \as Inputs,
    @Source[A := @Inputs.Bit, a := @Inputs.Bit::zero, x := \thunk (\return @Inputs.Bit::one)] \as Zero,
    @Source[A := @Inputs.Bit, a := @Inputs.Bit::one, x := \thunk (\return @Inputs.Bit::zero)] \as One,
  };
  \definition Bit: \VType := @Inputs.Bit;
  \definition zero: \squash[_](@Zero.boxed) = @Inputs.Bit^::zero := @Zero.result;
  \definition one: \squash[_](@One.boxed) = @Inputs.Bit^::one := @One.result;
  \definition forwarded: @Inputs.Bit^::one = @Inputs.Bit^::one := @One.forwarded;
}
```

## Boxes inside reflected termination proofs

When reflecting Program definitions, parameters and Boxes referenced by termination proofs also move into the Logic context.

```toml case
id = "boxes-in-reflected-termination-proofs"
scope = "module"
parameters = 'A: \VType, a: A'
expect = "accept"
```

```ref
\definition step: \U(A ~> \F(\RunStep[A, A])) :=
  \thunk (\cfun (s: A) => \return (\finish[A, A](a)));
\definition Terminates[s: A^]: \Prop :=
  \forall (P: A^ -> \Prop) ->
    (\forall (x: A^) ->
      (\step-match t: \RunStep[A^, A^] \return \Prop \with {
        | \continue next: P next
        | \finish output: \forall (Q: \Prop) -> Q -> Q
      }) (step^ x) -> P x) -> P s;
\definition terminates: Terminates a^ :=
  \fun (P: _) (h: _) =>
    h (\squash[_](\box[_](\return a))) (\fun (Q: \Prop) (q: Q) => q);
\definition result: \F(A) := \run[A, A](step, a) \by { terminates };
\definition reflectedResult: result^ = a^ := \refl(a^);
```
