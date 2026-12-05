from common.sources import package


def workspace(root, names):
    (root / "ref.toml").write_text("[workspace]\npackages = [" + ", ".join(f'"{name}"' for name in names) + "]\n", encoding="utf-8")
    return root


def definitions(width, carrier="A"):
    return "\n".join(rf"\definition id{i}[x: {carrier}]: {carrier} := x;" for i in range(width))


def namespace(root, width, imports, local=False):
    source = rf"\module Source(A: \Set) {{ {definitions(width)} }}"
    if local:
        uses = [
            rf"\module Local{i}(A: \Set) {{ \import {{ @Source[A := A] \as S }}; "
            rf"\definition use[x: A]: A := @S.id0 x; }}"
            for i in range(imports)
        ]
        return package(root, "namespaces", [], "\n".join([source, r"\module Main {", *uses, "}"]))
    entries = [r"@Types[] \as U"]
    uses = []
    for i in range(imports):
        if i % 2:
            entries.append(rf"@Source[A := @U.Unit -> @U.Unit] \as S{i}")
            uses.append(rf"\definition use{i}[x: @U.Unit]: @U.Unit := @S{i}.id0 (\fun (y: @U.Unit) => y) x;")
        else:
            entries.append(rf"@Source[A := @U.Unit] \as S{i}")
            uses.append(rf"\definition use{i}: @U.Unit := @S{i}.id0 @U.Unit::unit;")
    imports_block = r"\import { " + ", ".join(entries) + " };"
    lines = [source, r"\module Types { \inductive Unit: \Set := | unit: Unit; }",
             r"\module Main {", imports_block, *uses, "}"]
    return package(root, "namespaces", [], "\n".join(lines))


def chain(root, size, width):
    previous = None
    for i in range(size):
        name = f"p{i}"
        lines = [r"\module Core {"]
        if previous:
            lines.append(rf"\import {{ {previous}.Core[] \as D }};")
        for j in range(width):
            body = rf"@D.p{j}" if previous else r"\forall (P: \Prop) -> P -> P"
            lines.append(rf"\definition p{j}: \Prop := {body};")
        lines.append("}")
        entry = package(root, name, [previous] if previous else [], "\n".join(lines))
        previous = name
    return entry


def consumers(root, size, width):
    package(root, "base", [], rf"\module Core(A: \Set) {{ {definitions(width)} }}")
    names = []
    for i in range(size):
        name = f"user{i}"
        names.append(name)
        package(root, name, ["base"], r"\module Use(A: \Set) { \import { base.Core[A := A] \as B }; \definition id[x: A]: A := @B.id0 x; }")
    return workspace(root, names)


def independent(root, size, width, *, name="groups"):
    groups = []
    for i in range(size):
        declarations = []
        for j in range(width):
            declarations.extend([
                rf"\inductive T{j}: \Set := | zero: T{j};",
                rf"\definition Carrier{j}: \Set := T{j};",
                rf"\definition id{j}[x: T{j}]: T{j} := x;",
                rf"\definition value{j}: T{j} := id{j} T{j}::zero;",
            ])
        groups.append(rf"\module G{i} {{ " + "\n".join(declarations) + " }")
    entries = ", ".join(rf"@G{i}[]" for i in range(size))
    reads = [rf"\import {{ {entries} }};"]
    reads.extend(rf"\definition value{i}: @G{i}.Carrier0 := @G{i}.value0;" for i in range(size))
    groups.append(r"\module ReadBack { " + "\n".join(reads) + " }")
    return package(root, name, [], "\n".join(groups))


def checkpoint_disk(root, size, width):
    names = [f"p{i}" for i in range(size)]
    for name in names:
        independent(root, 32, width, name=name)
    return workspace(root, names)


def layered(root, size, width):
    def layer(name, dependencies):
        lines = [r"\module Core {"]
        if dependencies:
            entries = ", ".join(rf"{dep}.Core[] \as Dep{i}" for i, dep in enumerate(dependencies))
            lines.append(rf"\import {{ {entries} }};")
        for j in range(width):
            if dependencies:
                parts = " -> ".join(f"@Dep{i}.p{j}" for i in range(len(dependencies)))
                value = f"{parts} -> @Dep0.p{j}"
            else:
                value = r"\forall (P: \Prop) -> P -> P"
            lines.append(rf"\definition p{j}: \Prop := {value};")
        lines.append("}")
        package(root, name, dependencies, "\n".join(lines))

    bs = [f"b{i}" for i in range(size)]
    cs = [f"c{i}" for i in range(size)]
    layer("a", [])
    for name in bs:
        layer(name, ["a"])
    for name in cs:
        layer(name, bs)
    layer("d", cs)
    return workspace(root, ["a", *bs, *cs, "d"])
