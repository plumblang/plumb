use plumb::syntax::ast::{Decimal, ExprKind};
use plumb::syntax::parser::{dump, dump_expr, format, parse, parse_expr};
use plumb::syntax::span::SourceFile;

fn assert_parse(input: &str, expected: &str) {
    let source = SourceFile::new("expression.plumb", input);
    let (expr, diagnostics) = parse_expr(&source);
    assert!(diagnostics.is_empty(), "{input}: {diagnostics:?}");
    assert_eq!(dump_expr(&expr), expected, "{input}");
}

macro_rules! expression_cases {
    ($($name:ident: $input:expr => $expected:expr;)*) => {
        $(
            #[test]
            fn $name() {
                assert_parse($input, $expected);
            }
        )*
    };
}

expression_cases! {
    atom: "x" => "x";
    dotted_name: "sn_mag.select" => "sn_mag.select";
    infinity_alias: "∞" => "inf";
    word_alias_after_dot: "std.∀" => "std.forall";
    negation_vs_power: "-x^2" => "(neg (^ x 2))";
    grouping_negative_base: "(-x)^2" => "(^ (neg x) 2)";
    negative_exponent: "x^-2" => "(^ x (neg 2))";
    negative_power_in_exponent: "x^-2^3" => "(^ x (neg (^ 2 3)))";
    right_associative_power: "2^3^2" => "(^ 2 (^ 3 2))";
    grouped_left_power: "(2^3)^2" => "(^ (^ 2 3) 2)";
    division_after_power: "x^1/3" => "(/ (^ x 1) 3)";
    fractional_exponent: "x^(1/3)" => "(^ x (/ 1 3))";
    left_associative_division: "a/b/c" => "(/ (/ a b) c)";
    left_associative_multiplication: "a*b*c" => "(* (* a b) c)";
    left_associative_subtraction: "a-b-c" => "(- (- a b) c)";
    left_associative_addition: "a+b+c" => "(+ (+ a b) c)";
    same_additive_precedence: "a-b+c" => "(+ (- a b) c)";
    same_multiplicative_precedence: "a/b*c" => "(* (/ a b) c)";
    negate_before_multiplication: "-a*b" => "(* (neg a) b)";
    unary_and_binary_minus: "a - -b" => "(- a (neg b))";
    nested_unary_minus: "- -x" => "(neg (neg x))";
    mixed_multiplication_power: "a*b^c*d" => "(* (* a (^ b c)) d)";
    addition_vs_multiplication: "a+b*c" => "(+ a (* b c))";
    multiplication_vs_addition: "a*b+c" => "(+ (* a b) c)";
    parenthesized_sum: "(a+b)*c" => "(* (+ a b) c)";
    arithmetic_before_comparison: "a + b >= c * d" => "(chain (+ a b) >= (* c d))";
    comparison_chain: "0 <= f(x) - 1 <= b" => "(chain 0 <= (- (call f x) 1) <= b)";
    ascending_chain: "a < b ≤ c" => "(chain a < b <= c)";
    descending_chain: "a > b ≥ c" => "(chain a > b >= c)";
    equality_chain: "a == b ≠ c" => "(chain a == b != c)";
    equality_with_direction: "a == b > c != d >= e" => "(chain a == b > c != d >= e)";
    parenthesized_chain_direction: "(a < b) > c" => "(chain (chain a < b) > c)";
    chain_on_rhs: "a < (b > c)" => "(chain a < (chain b > c))";
    comparison_before_not: "not a == b" => "(not (chain a == b))";
    not_before_and: "not a and b" => "(and (not a) b)";
    not_before_or: "not a or b" => "(or (not a) b)";
    nested_not: "not not a < b" => "(not (not (chain a < b)))";
    parenthesized_not: "(not a) < b" => "(chain (not a) < b)";
    and_before_or: "a or b and c" => "(or a (and b c))";
    and_vs_or: "a and b or c and d" => "(or (and a b) (and c d))";
    left_associative_and: "a and b and c" => "(and (and a b) c)";
    left_associative_or: "a or b or c" => "(or (or a b) c)";
    grouped_or: "a and (b or c)" => "(and a (or b c))";
    empty_call: "f()" => "(call f)";
    positional_and_named_args: "f(g(x), y = 2)^2" => "(^ (call f (call g x) (= y 2)) 2)";
    path_call: "T.static_support(x)/newton(x)-1" => "(- (/ (call T.static_support x) (call newton x)) 1)";
    fold: "sum(f in sm, f.d3*f.Y^3)==0" => "(chain (fold sum f sm (* f.d3 (^ f.Y 3))) == 0)";
    fold_alias: "std.sum(x ∈ t, x)" => "(fold std.sum x t x)";
    index: r#"t["m_B"]"# => r#"(index t "m_B")"#;
    postfix_on_call: r#"T.make(a)["mass"]^2"# => r#"(^ (index (call T.make a) "mass") 2)"#;
    repeated_index: r#"t["a"]["b"]"# => r#"(index (index t "a") "b")"#;
    postfix_before_unary: r#"-x["a"]"# => r#"(neg (index x "a"))"#;
    postfix_before_power: r#"x^y["a"]"# => r#"(^ x (index y "a"))"#;
    index_on_grouped_binary: r#"(a+b)["c"]"# => r#"(index (+ a b) "c")"#;
    index_on_number: r#"1["c"]"# => r#"(index 1 "c")"#;
    escaped_string: r#""a\tb\n\"c\\d""# => r#""a\tb\n\"c\\d""#;
}

#[test]
fn decimal_storage_is_exact_and_canonical() {
    for (text, digits, exp10) in [
        ("1.00", "1", 0),
        ("1e0", "1", 0),
        ("0001.000", "1", 0),
        ("0", "0", 0),
        ("0.00e+100000000000000000000", "0", 0),
        ("0.0012300e-2", "123", -7),
        ("123000e+6", "123", 9),
        ("12345678901234567890123", "12345678901234567890123", 0),
        ("1e2147483647", "1", i32::MAX),
        ("1e-2147483648", "1", i32::MIN),
    ] {
        let (expr, diagnostics) = parse_expr(&SourceFile::new("decimal", text));
        assert!(diagnostics.is_empty(), "{text}: {diagnostics:?}");
        assert_eq!(
            expr.kind,
            ExprKind::Number(Decimal {
                scientific: text.contains(['e', 'E']).then(|| text.into()),
                digits: digits.into(),
                exp10
            }),
            "{text}"
        );
    }
}

#[test]
fn formatter_normalizes_scientific_notation_and_preserves_plain_decimals() {
    for (input, expected) in [
        ("122e17", "122e17"),
        ("225e-20", "225e-20"),
        ("0.000001", "1e-6"),
        ("1e-5", "1e-5"),
        ("2e-2", "2e-2"),
        ("2.4200", "2.42"),
        ("1057.845", "1057.845"),
        ("116592071.5", "116592071.5"),
        ("12e2147483647", "12e2147483647"),
        ("12e-2147483648", "12e-2147483648"),
    ] {
        let source = SourceFile::new("input.plumb", format!("def x = {input}"));
        let parsed = parse(&source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let formatted = format(&parsed.module, &source);
        assert_eq!(formatted, format!("def x = {expected}\n"));
        let round_trip = SourceFile::new("canonical.plumb", formatted);
        let reparsed = parse(&round_trip);
        assert!(
            reparsed.diagnostics.is_empty(),
            "{:?}",
            reparsed.diagnostics
        );
        assert_eq!(dump(&reparsed.module), dump(&parsed.module));
        assert_eq!(format(&reparsed.module, &round_trip), round_trip.text);
    }
}

#[test]
fn formatter_round_trips_two_operator_trees() {
    let operators = ["+", "-", "*", "/", "^", "and", "or", "<", ">=", "==", "!="];
    for a in operators {
        for b in operators {
            for expr in [
                format!("(x {a} y) {b} z"),
                format!("x {a} (y {b} z)"),
                format!("x {a} -(y {b} z)"),
                format!("x {a} not (y {b} z)"),
            ] {
                let file = SourceFile::new("generated.plumb", format!("def test = {expr}"));
                let ast = parse(&file);
                assert!(ast.diagnostics.is_empty(), "{expr}: {:?}", ast.diagnostics);
                let formatted = format(&ast.module, &file);
                let formatted_file = SourceFile::new("canonical.plumb", &formatted);
                let reparse = parse(&formatted_file);
                assert!(
                    reparse.diagnostics.is_empty(),
                    "{formatted}: {:?}",
                    reparse.diagnostics
                );
                assert_eq!(
                    dump(&reparse.module),
                    dump(&ast.module),
                    "{expr} -> {formatted}"
                );
                assert_eq!(format(&reparse.module, &formatted_file), formatted);
            }
        }
    }
}
