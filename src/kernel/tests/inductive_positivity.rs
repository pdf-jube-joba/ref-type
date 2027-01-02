use kernel::{
    environment::{Environment, InductiveSpec},
    ids::{InductiveId, SymbolId},
    sort::{BaseSort, Sort},
    syntax::Node,
};

#[test]
fn recursive_fields_require_a_supported_strictly_positive_shape() {
    let mut env = Environment::new();
    let a = env.arena().clone();
    let sort = Sort::Base(BaseSort::Set(0));
    let unit_id = InductiveId(0);
    let unit = a.alloc(Node::IndType {
        inductive: unit_id,
        parameters: vec![],
    });
    env.register_inductive(
        unit_id,
        InductiveSpec {
            parameters: vec![],
            arity: a.sort(sort),
            constructors: vec![unit],
            sort,
        },
    )
    .unwrap();
    let id = InductiveId(1);
    let d = a.alloc(Node::IndType {
        inductive: id,
        parameters: vec![],
    });
    let product = |domain, body| {
        a.alloc(Node::Product {
            var: SymbolId::ANONYMOUS,
            domain,
            body,
        })
    };
    let pow = a.alloc(Node::PowerSet { set: d });
    let nested_pow = a.alloc(Node::PowerSet { set: pow });
    for field in [pow, nested_pow, product(d, unit), product(unit, pow)] {
        let result = env.register_inductive(
            id,
            InductiveSpec {
                parameters: vec![],
                arity: a.sort(sort),
                constructors: vec![product(field, d)],
                sort,
            },
        );
        assert!(
            result
                .unwrap_err()
                .to_string()
                .contains("non-strictly-positive")
        );
        assert!(env.inductive(id).is_none());
    }
    env.register_inductive(
        id,
        InductiveSpec {
            parameters: vec![],
            arity: a.sort(sort),
            constructors: vec![d, product(d, d), product(product(unit, d), d)],
            sort,
        },
    )
    .unwrap();
}
