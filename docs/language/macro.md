# Macros

Use the opening `\use` block to select macros from module instances bound by earlier imports. Give a selection a new name with `\as`. Different instances of one macro may have different captures.

```text
\module Templates(A: \Set, a: A) {
  \macro value() := a;
}
\module Example(A: \Set, a, b: A) {
  \import { @Templates[A := A, a := a] \as left, @Templates[A := A, a := b] \as right };
  \use { @left.value \as first, @right.value \as second };
  \macro before() := first!{};
  \module Child {
    \definition law: a = a := \refl(before!{});
  }
  \macro after() := second!{};
}
```

The child inherits `before`, `first` and `second` at its declaration. A later parent declaration such as `after` is outside that scope. Local definitions and uses must introduce distinct names within a module. A child can shadow an inherited macro. The use block selects an existing alias's macro and cannot instantiate modules. The opening blocks cannot call a macro from their own later body.

## Patterns and calls

A math macro matches symbols within `\( ... \)`. A named macro starts with its name and `!{`.

```text
\module Operations(A: \Set, op: A -> A -> A) {
  \math-macro add($left, \+, $right) := op $left $right;
  \macro tagged($term, "keep") := $term;
  \definition combine[x, y: A]: A := \(x + y \);
  \definition keep[x: A]: A := tagged!{x "keep"};
}
```

Separate pattern elements with commas in definitions; separate call elements with whitespace or token boundaries.
The macro name and `!` must be adjacent.

| Pattern | Captures or matches |
| --- | --- |
| `$name` | One ordinary expression |
| `name` | One symbol or quoted token, in named macros |
| `..name` | The remaining sequence, in named macros; at most one at the end of each sequence |
| `\+` | A fixed symbol token |
| `"tag"` | A fixed quoted token |
| `(pattern, ...)` | A nested sequence |

The reserved symbols `->`, `~>`, `<-`, `=>`, `:=`, `|`, `:`, `;`, `.`, `,`, `=`, `!`, `::`, `^`, and `@` cannot be fixed macro tokens.
Math macro captures must use `$name`, and each math macro pattern must contain at least one fixed symbol or quoted token.
Capture names must be unique across the entire pattern, including nested sequences.
Use `{ f x }` to pass an ordinary compound expression as one argument, and `( ... )` for a nested macro sequence.

Free names in a template resolve at the definition site; captured expressions resolve in the call-site scope.
Binders introduced by a macro do not capture names from the call site.
For a capture containing `_`, the values inferred at each expanded occurrence are equated with one contextual metavariable.
If the capture itself contains a lambda, the entire expression is compared under its binders.
Separate captures and separate calls are inferred independently.
Math macros match the entire sequence at each parenthesis level. When several candidates match, selection prefers the leftmost fixed token, then the shortest distance from the call-site scope, then the introduction order within each module.

## Token matching and recursion

Named macro templates can use `\tmatch`.

```text
\macro last(..r) := \tmatch r {
  | () => defaultValue
  | ($t) => $t
  | ($t, ..rest) => last!{..rest}
};
```

Here `defaultValue` is an expression already in scope.
Branches are tried in order; only the first matching branch is expanded.
Patterns can match fixed symbols, quoted tokens, and sequences; `_` matches any input.
Exhaustiveness is not required, but an actual call with no matching branch is an error.
Branch captures are scoped to that branch. Free names in every branch are validated when the macro is declared.

> [!warning]
> Parenthesized sequences are not flattened automatically.

Within one module body, local macro templates can refer to one another, including forward and mutually recursive references. Each template retains the names at its definition site when called from a child or imported instance.
Introducing a macro under an alias preserves the original instantiation for internal references and self-references.
Ordinary term names resolve at the template's declaration. A template can select a bound export with `@alias.item`.
Module headers and parameter types use the parent's macro scope at the child declaration.
Cyclic instantiation dependencies report the dependency path and declaration locations.
The expansion depth limit is 128.
