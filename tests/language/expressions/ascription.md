# Checking with type ascriptions

## Logic type ascriptions

Lambda arguments are inferred from expected types, and type ascriptions survive macro expansion and module specialization.

```toml case
id = "ascription-infers-types-and-works-through-macros-and-modules"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Annotated(A: \Set, a: A) {
  \macro typed($x) := $x \of A;
  \definition value: A := typed!{a};
  \definition inferred: A := a \of _;
  \definition identity: A -> A := (\fun (x: _) => x) \of A -> A;
  \definition applied: A := (identity \of A -> A) a;
  \definition kind: \SetKind := \Set \of \SetKind;
  \definition local: A := \block {
    \let x: A := a \of A \then
    \return x
  };
}
\module UseTypes {
  \inductive Unit: \Set := | unit: Unit;
}
\module Use {
  \import {
    @UseTypes[] \as Inputs,
    @Annotated[A := @Inputs.Unit, a := @Inputs.Unit::unit] \as M,
  };
  \definition Unit: \Set := @Inputs.Unit;
  \definition value: Unit := @M.value;
  \definition equal: @M.value = Unit::unit := \refl(Unit::unit);
}
```

## Program type ascriptions

Values and computations can be ascribed the types of their respective judgments and used in application and reflection.

```toml case
id = "ascription-supports-program-values-computations-and-reflection"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module AnnotatedProgram(A: \VType, a: A) {
  \definition value: A := a \of A;
  \definition inferred: A := a \of _;
  \definition computation: \F A := (\return a) \of \F A;
  \definition identity: A -> A := (\fun (x: _) => \return x) \of A -> A;
  \definition applied: \F A := (identity \of A -> A) (a \of A);
  \definition explicit: \F A := (identity \of A ~> \F A) a;
  \definition thunk: \U(A ~> \F A) := \thunk identity;
  \definition forced: \F A := \force (thunk \of \U(A ~> \F A)) a;
  \definition reflected: value^ = a^ := \refl(a^);
  \check computation: \F A;
  \check a \of A: A;
}
\module ProgramUseTypes {
  \inductive Unit: \VType := | unit: Unit;
}
\module ProgramUse {
  \import {
    @ProgramUseTypes[] \as Inputs,
    @AnnotatedProgram[A := @Inputs.Unit, a := @Inputs.Unit::unit] \as M,
  };
  \definition Unit: \VType := @Inputs.Unit;
  \definition value: Unit := @M.value;
  \definition computation: \F Unit := @M.forced;
}
```

## Mismatched Logic types

The original term's type does not match the ascription.

```toml case
id = "logic-ascription-type-mismatch"
scope = "module"
expect = "reject"
parameters = '''A: \Set, B: \Set, a: A'''
```

```ref
\definition value: A := a \of B;
```

## Mismatched Program value types

The original term's type does not match the ascription.

```toml case
id = "program-value-ascription-type-mismatch"
scope = "module"
expect = "reject"
parameters = '''A: \VType, B: \VType, a: A'''
```

```ref
\definition value: A := a \of B;
```

## Mismatched Program computation types

The original term's type does not match the ascription.

```toml case
id = "program-computation-ascription-type-mismatch"
scope = "module"
expect = "reject"
parameters = '''A: \VType, B: \VType, a: A'''
```

```ref
\definition value: \F A := (\return a) \of \F B;
```

## Ascribing subset elements with their carrier type

A subset element can be ascribed its base type and used as a value of that type.

```toml case
id = "subset-ascription-to-carrier"
scope = "module"
expect = "accept"
name = "Widen"
parameters = '''A: \Set, S: \Pow A, s: \Cast[A] S'''
```

```ref
\definition value: A := s \of A;
\definition equal: value = s := \refl(s);
```

## Carrier ascriptions do not prove subset membership

A value ascribed its base type is used as a subset value without a membership proof.

```toml case
id = "carrier-ascription-does-not-prove-membership"
scope = "module"
expect = "reject"
name = "Narrow"
parameters = '''A: \Set, S: \Pow A, s: \Cast[A] S'''
```

```ref
\definition value: \Cast[A] S := s \of A;
```
