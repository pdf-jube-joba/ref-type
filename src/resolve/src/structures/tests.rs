use super::*;

#[test]
fn namespace_arguments_specialize_their_nested_namespace_references() {
    let modules = syntax::parse::str_parse_modules(
        r"
        \module Chart(I: \Set, data: I -> I) {
            \definition chart[i: I]: I := data i;
        }
        \module Use(I: \Set, frame: I -> I) {
            \definition value: I -> I := frame;
        }
        \module Source(I: \Set, data: I -> I) {
            \import { @Chart[I := I, data := data] \as C,
                @Use[I := I, frame := \fun (i: I) => @C.chart i] \as Build };
        }
        \module Consumer(A: \Set, f: A -> A) {}
        ",
    )
    .unwrap();
    let mut session = Session::default();
    for module in &modules {
        session.append(module).unwrap();
    }
    let resolver = &session.resolver;
    let source = resolver.scopes[0].children["Source"];
    let consumer = resolver.scopes[0].children["Consumer"];
    let build = resolver.scopes[source.0 as usize].imports["Build"];
    let reference = |module: ModuleId, name: &str| SExp::AccessPath {
        access: LocalAccess::Resolved {
            module,
            access: Name(
                name.to_owned(),
                Some(resolver.scopes[module.0 as usize].names[name]),
            ),
            display: name.to_owned(),
            span: SourceSpan::default(),
        },
        parameters: Vec::new(),
    };
    let substitutions = HashMap::from([
        (
            resolver.scopes[source.0 as usize].names["I"],
            reference(consumer, "A"),
        ),
        (
            resolver.scopes[source.0 as usize].names["data"],
            reference(consumer, "f"),
        ),
    ]);
    let mut specialized =
        resolver.substitute_front_expression(&reference(build, "value"), &substitutions);
    let mut charts = 0;
    macros::walk_sexp_mut(&mut specialized, &mut |node| {
        let SExp::AccessPath { access, .. } = node else {
            return;
        };
        let name = match access {
            LocalAccess::Resolved { access, .. } => access,
            LocalAccess::Instantiated { child, .. } => child,
            _ => return,
        };
        if name.as_str() != "chart" {
            return;
        }
        charts += 1;
        let LocalAccess::Instantiated { path, .. } = access else {
            panic!("chart still belongs to the generic source namespace");
        };
        let ModuleInstantiatePath::FromRoot { calls } = path.as_ref() else {
            panic!("expected an explicit source namespace");
        };
        assert_eq!(calls.len(), 1);
        assert_eq!(calls[0].0.as_str(), "Chart");
        for (label, caller) in [("I", "A"), ("data", "f")] {
            let (_, argument) = calls[0].1.iter().find(|(name, _)| name.0 == label).unwrap();
            let SExp::AccessPath {
                access: LocalAccess::Resolved { access, .. },
                ..
            } = argument
            else {
                panic!("caller argument was replaced again");
            };
            assert_eq!(
                access.1,
                Some(resolver.scopes[consumer.0 as usize].names[caller])
            );
        }
    });
    assert_eq!(charts, 1);
}

#[test]
fn imported_signature_rebases_a_dependent_namespace_guard() {
    let modules = syntax::parse::str_parse_modules(
        r"
        \module Provider(R: \Set, ring: R) {
            \module Ops { \module Guard(A: \Set) {} }
        }
        \module Generic(R: \Set, ring: R) {
            \import { @Provider[R := R, ring := ring].Ops[] \as Ops };
            \definition value: \Set := R;
        }
        \module Consumer(A: \Set, a: A, B: \Set, b: B) {
            \import { @Generic[R := A, ring := a] \as Left,
                @Generic[R := B, ring := b] \as Right };
        }
        ",
    )
    .unwrap();
    let mut session = Session::default();
    for module in &modules {
        session.append(module).unwrap();
    }
    let resolver = &mut session.resolver;
    let generic = resolver.scopes[0].children["Generic"];
    let consumer = resolver.scopes[0].children["Consumer"];
    let operations = resolver.scopes[generic.0 as usize].imports["Ops"];
    let import = resolver
        .imports
        .iter()
        .find_map(|(&key, value)| (value.target == operations).then_some(key))
        .unwrap();
    let guard = SExp::ModuleInstance {
        path: Box::new(ModuleInstantiatePath::FromModule {
            module: operations,
            calls: vec![(
                Name("Guard".into(), None),
                vec![(Name("A".into(), None), SExp::Sort(syntax::sort::Sort::Set(0)))],
            )],
        }),
        import_name: Name("Ops".into(), Some(import)),
    };

    resolver.current = consumer;
    for (alias, carrier, ring) in [("Left", "A", "a"), ("Right", "B", "b")] {
        let selected = resolver.scopes[consumer.0 as usize].imports[alias];
        let access = LocalAccess::Resolved {
            module: selected,
            access: Name(
                "value".into(),
                Some(resolver.scopes[selected.0 as usize].names["value"]),
            ),
            display: "value".into(),
            span: SourceSpan::default(),
        };
        let SExp::ModuleInstance { path, .. } =
            resolver.instantiate_front_expression(&guard, &access)
        else {
            panic!("expected a namespace guard");
        };
        let ModuleInstantiatePath::FromRoot { calls } = *path else {
            panic!("guard retained the generic provider");
        };
        assert_eq!(
            calls.iter().map(|(name, _)| name.as_str()).collect::<Vec<_>>(),
            ["Provider", "Ops", "Guard"]
        );
        for (argument, caller) in [("R", carrier), ("ring", ring)] {
            let (_, value) = calls[0].1.iter().find(|(name, _)| name.0 == argument).unwrap();
            let SExp::AccessPath {
                access: LocalAccess::Resolved { access, .. },
                ..
            } = value
            else {
                panic!("expected a distinct caller binding");
            };
            assert_eq!(access.1, Some(resolver.scopes[consumer.0 as usize].names[caller]));
        }
        assert!(matches!(&calls[2].1[0].1, SExp::Sort(syntax::sort::Sort::Set(0))));
    }
}
