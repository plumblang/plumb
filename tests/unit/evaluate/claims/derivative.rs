use plumb::evaluate::claims::derivative::{simplify_deep, simplify_pricing};
use plumb::evaluate::claims::{Function, Scalar};
use plumb::syntax::ast::BinOp;

#[test]
fn scalar_pricing_matches_deep_normalization() {
    let x = Scalar::Variable("x".into());
    let zero = Scalar::int(0);
    let one = Scalar::int(1);
    let add = |a, b| Scalar::binary(BinOp::Add, a, b);
    let mul = |a, b| Scalar::binary(BinOp::Mul, a, b);
    let div = |a, b| Scalar::binary(BinOp::Div, a, b);
    let fraction = div(
        add(mul(Scalar::int(7), x.clone()), Scalar::int(3)),
        add(one, x),
    );
    let term = Scalar::Call(Function::Ln, vec![add(fraction.clone(), fraction.clone())]);
    let square = Scalar::binary(BinOp::Pow, term.clone(), Scalar::int(2));
    for expression in [
        div(add(square, fraction.clone()), fraction),
        Scalar::binary(BinOp::Sub, term.clone(), term.clone()),
        div(term, zero),
    ] {
        assert_eq!(
            simplify_pricing(&expression).map(|r| r.expression()),
            simplify_deep(&expression, false),
            "{expression:?}"
        );
    }
}
