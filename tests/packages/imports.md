# Package imports and external modules

## Package and local imports agree on their arguments

A dependency import and a local import agree on their carrier when both select the same type parameter.

```toml case
id = "packages-resolve-temporary-module-expressions"
scope = "package"
expect = "accept"
entry = "main"
```

```toml file=shared/ref.toml
[package]
name = "shared"
```

```ref file=shared/src/root.ref
\module Family(A: \Set) {
  \definition Carrier: \Set := A;
}
```

```toml file=main/ref.toml
[package]
name = "main"
[dependencies]
shared = { path = "../shared" }
```

```ref file=main/src/root.ref
\module Local(A: \Set) {
  \definition Carrier: \Set := A;
}
\module Consumer(A: \Set) {
  \import {
    shared.Family[A := A] \as Dependency,
    @Local[A := A] \as Local,
  };
  \definition same[x: @Dependency.Carrier]: @Local.Carrier := x;
}
```

## Packages resolve dependencies and local children

A package shared through two dependency paths and a local child module can be imported together.

```toml case
id = "packages-resolve-dependencies-and-local-children"
scope = "package"
expect = "accept"
entry = "app"
```

```toml file=shared/ref.toml
[package]
name = "shared"
```

```ref file=shared/src/root.ref
\module Truth {
  \definition proposition: \Prop := \forall (P: \Prop) -> P -> P;
}
```

```toml file=left/ref.toml
[package]
name = "left"
[dependencies]
shared = { path = "../shared" }
```

```ref file=left/src/root.ref
\module Source {
  \import { shared.Truth[] \as T };
  \definition proposition: \Prop := @T.proposition;
}
```

```toml file=right/ref.toml
[package]
name = "right"
[dependencies]
shared = { path = "../shared" }
```

```ref file=right/src/root.ref
\module Source {
  \import { shared.Truth[] \as T };
  \definition proposition: \Prop := @T.proposition;
}
```

```toml file=app/ref.toml
[package]
name = "app"
[dependencies]
left = { path = "../left" }
right = { path = "../right" }
```

```ref file=app/src/root.ref
\module Child {
  \definition proposition: \Prop := \forall (P: \Prop) -> P -> P;
}
\module Client {
  \import {
    @Child[] \as Local,
    left.Source[] \as L,
    right.Source[] \as R,
  };
  \definition fromLeft: \Prop := @L.proposition;
  \definition fromRight: \Prop := @R.proposition;
  \definition fromChild: \Prop := @Local.proposition;
}
```

## Cyclic dependencies

Package dependencies are cyclic.

```toml case
id = "cyclic-dependencies"
scope = "package"
expect = "reject"
entry = "a"
```

```toml file=a/ref.toml
[package]
name = "a"
[dependencies]
b = { path = "../b" }
```

```toml file=b/ref.toml
[package]
name = "b"
[dependencies]
a = { path = "../a" }
```

```ref file=a/src/root.ref
\module Main {}
```

```ref file=b/src/root.ref
\module Main {}
```

## Package root imports in child signatures

An external child uses a dependency alias in its signature and a macro selected by the package opening in its body.

```toml case
id = "package-root-import-in-child-signature"
scope = "package"
expect = "accept"
entry = "app"
```

```toml file=base/ref.toml
[package]
name = "base"
```

```ref file=base/src/root.ref
\module Types {
  \definition Truth: \Prop := \forall (P: \Prop) -> P -> P;
  \macro retain($x) := $x;
}
```

```toml file=app/ref.toml
[package]
name = "app"
[dependencies]
base = { path = "../base" }
```

```ref file=app/src/root.ref
\import { base.Types[] \as T };
\use { @T.retain \as keep };
\module Child(p: @T.Truth);
```

```ref file=app/src/Child.ref
\definition proof: @T.Truth := keep!{p};
```

## Package roots require manifest dependencies

A package name from the workspace is outside the lexical scope of a sibling package.

```toml case
id = "package-root-sibling-without-dependency"
scope = "workspace"
expect = "reject"
```

```toml file=ref.toml
[workspace]
packages = ["base", "app"]
```

```toml file=base/ref.toml
[package]
name = "base"
```

```ref file=base/src/root.ref
\module Types {}
```

```toml file=app/ref.toml
[package]
name = "app"
```

```ref file=app/src/root.ref
\import { @base[].Types[] \as T };
\module Child {}
```

## External parameter inference

An external module parameter retains an unresolved type.

```toml case
id = "external-parameter-inference"
scope = "package"
expect = "reject"
```

```ref file=src/root.ref
\module Child(A: _);
```

```ref file=src/Child.ref

```

## External Program parameters in child modules

Program module parameters are also substituted into child modules in external files.

```toml case
id = "external-program-parameters-in-child-modules"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Source(X: \VType, x: X);
\module ConsumerTypes {
  \inductive Unit: \VType := | unit: Unit;
}
\module Consumer {
  \import {
    @ConsumerTypes[] \as Inputs,
    @Source[X := @Inputs.Unit, x := @Inputs.Unit::unit] \as S,
    @Source[X := @Inputs.Unit, x := @Inputs.Unit::unit].Child[] \as C,
  };
  \definition Unit: \VType := @Inputs.Unit;
  \check @S.value: Unit;
  \check @S.result: \F(Unit);
  \check @C.value: Unit;
  \definition package: \Box[\F(Unit)] := \box[\F(Unit)](\return(@C.value));
  \normalize \squash[\F(Unit)](package);
}
```

```ref file=src/Source.ref
\definition value: X := x;
\definition result: \F(X) := \return x;
\module Child;
```

```ref file=src/Source/Child.ref
\definition value: X := x;
```

## External child module inherits parent import aliases

Child modules in external files can also use their parent's import aliases.

```toml case
id = "external-child-module-inherits-parent-import-aliases"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Source {
  \definition value: \Prop := \forall (P: \Prop) -> P -> P;
}
\module Parent;
```

```ref file=src/Parent.ref
\import { @Source[] \as Shared };
\module Child;
```

```ref file=src/Parent/Child.ref
\definition inherited: \Prop := @Shared.value;
```

## Parent and external references share checked child declarations

Child module declarations can be referenced both inside and outside the parent.

```toml case
id = "parent-and-external-references-share-checked-child-declarations"
scope = "package"
expect = "accept"
```

```ref file=src/root.ref
\module Parent {
  \module Child {
    \definition marker: \Prop := \forall (P: \Prop) -> P -> P;
  }
  \module LocalCheck {
    \import { @Child[] \as Local };
    \infer @Local.marker;
  }
}
\module Other {
  \import { @Parent[].Child[] \as External };
  \infer @External.marker;
}
```

