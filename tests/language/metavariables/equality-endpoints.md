# Equality endpoints

## Composing equalities through a computed endpoint

The two proofs meet at the value of a composition. A conversion unfolds the
explicit middle endpoint to the term in the hypotheses.

```toml scenario
id = "computed-equality-endpoint"
scope = "package"
```

```ref file=src/root.ref
\module Case(A: \Set, f,g: A -> A, u,a,c,d: A, p: a = f (g u), q: f (g u) = c, other: d = c) {
  \macro trans($A) :=
    (\fun (law: \forall (a, b, c: $A) -> a = b -> b = c -> a = c) => law)
    (\fun (a, b, c: $A)(ab: a = b)(bc: b = c) =>
      \idelim b = c \with x: $A => a = x \by { base: ab, equality: bc });
  \definition at[h: A -> A][x: A]: A := h x;
  \module Check;
}
```

```toml step
id = "explicit-middle"
expect = "accept"
```

```ref file=src/Case/Check.ref
\definition composed: a = c := trans!{A} _ (at (\fun (x: A) => f (g x)) u) _ p q;
```

```toml step
id = "different-middle"
expect = "reject"
```

```ref file=src/Case/Check.ref
\definition composed: a = c := trans!{A} _ (at (\fun (x: A) => f (g x)) u) _ p other;
```

For a current inference-limit probe, use the accepted step's source and replace
`\fun (x: A) => f (g x)` with `_`, keeping the declared type `a = c` and both
proofs. The annotations and the proofs are sufficient after exhibiting the
function explicitly. Inferring a function from its value at one point can
admit multiple solutions, so this probe establishes no acceptance or rejection
requirement.
