use plumb::syntax::ast::{ExprKind, ItemKind, Type, TypeArg};
use plumb::syntax::diag::Code;
use plumb::syntax::parser::{dump, dump_expr, format, parse, parse_expr};
use plumb::syntax::span::SourceFile;

fn expression(text: &str) -> String {
    let (expr, diagnostics) = parse_expr(&SourceFile::new("quantity", text));
    assert!(diagnostics.is_empty(), "{text}: {diagnostics:?}");
    dump_expr(&expr)
}

fn apply_fix(source: &str, code: Code) -> String {
    let file = SourceFile::new("quantity", source);
    let (expr, diagnostics) = parse_expr(&file);
    assert!(matches!(expr.kind, ExprKind::Error));
    let [diagnostic] = &diagnostics[..] else {
        panic!("expected one diagnostic for {source}: {diagnostics:?}");
    };
    assert_eq!(diagnostic.code, code);
    assert!(!diagnostic.help.is_empty());
    let fix = diagnostic.fix.as_ref().expect("fix");
    let mut fixed = source.to_owned();
    fixed.replace_range(
        fix.span.start as usize..fix.span.end as usize,
        &fix.replacement,
    );
    fixed
}

#[test]
fn chained_divisions_become_signed_factors() {
    let text = "70 km/s/Mpc";
    let (expr, diagnostics) = parse_expr(&SourceFile::new("Hubble rate", text));
    assert!(diagnostics.is_empty());
    let ExprKind::Quantity { value, unit } = expr.kind else {
        panic!("expected quantity");
    };
    assert_eq!((value.digits.as_str(), value.exp10), ("7", 1));
    assert_eq!(
        unit.factors
            .iter()
            .map(|(sym, exp)| (sym.text.as_str(), *exp))
            .collect::<Vec<_>>(),
        [("km", 1), ("s", -1), ("Mpc", -1)]
    );
    assert_eq!(
        &text[unit.span.start as usize..unit.span.end as usize],
        "km/s/Mpc"
    );
}

#[test]
fn signed_and_zero_exponents() {
    assert_eq!(expression("9.8 m/s^2"), "(qty 9.8 m/s^2)");
    assert_eq!(expression("2 GeV^-2"), "(qty 2 GeV^-2)");
    assert_eq!(expression("2 kg*m^0/s^-2"), "(qty 2 kg*m^0*s^2)");
    assert_eq!(expression("2 kg/m^128"), "(qty 2 kg/m^128)");
    assert_eq!(expression("2 GeV^-128"), "(qty 2 GeV^-128)");
}

#[test]
fn whitespace_switches_unit_product_to_arithmetic() {
    for (source, expected) in [
        ("1/2 mag", "(/ 1 (qty 2 mag))"),
        ("2 kpc / x", "(/ (qty 2 kpc) x)"),
        ("2 kpc /x", "(/ (qty 2 kpc) x)"),
        ("2 kpc/ x", "(/ (qty 2 kpc) x)"),
        ("2 m * x", "(* (qty 2 m) x)"),
        ("2 m/2", "(/ (qty 2 m) 2)"),
        ("2 m^2", "(qty 2 m^2)"),
        ("(2 m)^2", "(^ (qty 2 m) 2)"),
    ] {
        assert_eq!(expression(source), expected, "{source}");
    }
}

#[test]
fn touching_letter_is_a_unit_except_when_it_is_the_exponent() {
    assert_eq!(expression("1eV"), "(qty 1 eV)");
    assert_eq!(expression("1e-6eV"), "(qty 1e-6 eV)");
    assert_eq!(expression("1e6 eV"), "(qty 1000000 eV)");
}

#[test]
fn newline_between_number_and_name_prevents_unit() {
    let (expr, diagnostics) = parse_expr(&SourceFile::new("newline", "2 -- inline\nkpc"));
    assert!(matches!(expr.kind, ExprKind::Error));
    assert_eq!(diagnostics[0].code, Code::UnexpectedToken);
    let file = SourceFile::new("newline", "def count = 2\ndef rate = 70 km/s/Mpc");
    let parsed = parse(&file);
    assert!(parsed.diagnostics.is_empty());
    assert!(dump(&parsed.module).contains("(def count (params) 2)"));
}

#[test]
fn juxtaposition_fix_inserts_multiplication() {
    for input in ["2 sqrt(2)", "2sqrt(2)", "2   sqrt (2)"] {
        let fixed = apply_fix(input, Code::Juxtaposition);
        assert_eq!(expression(&fixed), "(* 2 (call sqrt 2))");
    }
}

#[test]
fn unknown_unit_points_to_symbol_and_suggests_multiplication() {
    let fixed = apply_fix("3 delta", Code::UnknownUnit);
    assert_eq!(fixed, "3 * delta");
    assert_eq!(expression(&fixed), "(* 3 delta)");

    for (source, symbol) in [("2 km/sec", "sec"), ("2 kpc*hz", "hz"), ("2 msec", "msec")] {
        let (expr, diagnostics) = parse_expr(&SourceFile::new("unknown", source));
        assert!(matches!(expr.kind, ExprKind::Error));
        assert_eq!(diagnostics[0].code, Code::UnknownUnit);
        let span = diagnostics[0].primary.span;
        assert_eq!(&source[span.start as usize..span.end as usize], symbol);
    }
}

#[test]
fn greek_letters_do_not_change_unit_symbols_or_imply_multiplication() {
    assert_eq!(expression("1 Ohm * Ω"), "(* (qty 1 Ohm) Ω)");
    assert_eq!(expression("1 um / μ"), "(/ (qty 1 um) μ)");
    assert_eq!(expression("2 /m_θ"), "(/ 2 m_θ)");
    assert_eq!(apply_fix("2Ω", Code::UnknownUnit), "2 * Ω");
    assert_eq!(apply_fix("3 μ", Code::UnknownUnit), "3 * μ");
    assert_eq!(apply_fix("4 ρ(θ)", Code::Juxtaposition), "4 * ρ(θ)");
    for (source, hint) in [("1 Ω", "Ohm"), ("1 μm", "`um`"), ("1 μ", "`u`")] {
        let (_, diagnostics) = parse_expr(&SourceFile::new("quantity", source));
        assert!(diagnostics[0].help[0].contains(hint), "{diagnostics:?}");
    }
}

#[test]
fn loose_exponent_fix_preserves_unit_intent() {
    for source in ["2 kpc ^2", "2 kpc^ 2", "2 kpc^- 2", "2 kpc^ -2"] {
        let fixed = apply_fix(source, Code::LooseUnit);
        assert!(
            expression(&fixed).starts_with("(qty 2 kpc^"),
            "{source} -> {fixed}"
        );
    }
}

#[test]
fn invalid_and_overflowing_exponents_are_diagnosed() {
    for source in [
        "1e+",
        "1e2147483648",
        "1e-2147483649",
        "1 m^128",
        "1 m^-129",
        "1 m/s^-128",
    ] {
        let (expr, diagnostics) = parse_expr(&SourceFile::new("overflow", source));
        assert!(matches!(expr.kind, ExprKind::Error));
        assert_eq!(diagnostics[0].code, Code::MalformedNumber, "{source}");
    }
    let (_, diagnostics) = parse_expr(&SourceFile::new("fractional power", "2 m^0.5"));
    assert_eq!(diagnostics[0].code, Code::UnexpectedToken);
}

#[test]
fn unit_types_and_path_arguments_are_distinct() {
    let file = SourceFile::new(
        "types",
        "def x: Scalar[astro.role, km/s/Mpc, 1] = 2 MeV\ndef y: s = 3 s",
    );
    let parsed = parse(&file);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let [x, y] = &parsed.module.items[..] else {
        panic!("expected two items")
    };
    let ItemKind::Def(x) = &x.kind else {
        panic!("expected definition")
    };
    let ItemKind::Def(y) = &y.kind else {
        panic!("expected definition")
    };
    let Some(Type::Named { args, .. }) = &x.ty else {
        panic!("expected named type")
    };
    assert!(matches!(&args[0], TypeArg::Name(path) if path.dotted() == "astro.role"));
    assert!(matches!(&args[1], TypeArg::Unit(unit) if unit.factors.len() == 3));
    assert!(matches!(&args[2], TypeArg::Unit(unit) if unit.factors[0].0.text == "1"));
    assert!(matches!(&y.ty, Some(Type::Unit(unit)) if unit.factors[0].0.text == "s"));
}

#[test]
fn canonical_formatter_disambiguates_quantity_power() {
    let file = SourceFile::new("powers", "def x: m*s^-2 = ((2 kpc)^2) / 2 m / s");
    let parsed = parse(&file);
    assert!(parsed.diagnostics.is_empty());
    let canonical = format(&parsed.module, &file);
    assert_eq!(canonical, "def x: m/s^2 = (2 kpc)^2 / 2 m / s\n");
    let reparsed = parse(&SourceFile::new("canonical", canonical));
    assert!(reparsed.diagnostics.is_empty());
    assert_eq!(dump(&reparsed.module), dump(&parsed.module));
}

#[test]
fn selected_core_disambiguates_only_declared_units_and_round_trips() {
    use plumb::syntax::parser::UnitSymbols;
    let core = SourceFile::new(
        "core.plumb",
        r#"
-- unit phantom "not a declaration": m = 1 m "example"
units {
  pace "test speed": m/s = 1 furlong/s "example"
  furlong "test length": m = 201.168 m "example"
}
unit lap "test lap": m = 2 * pi * 1 furlong "example"
"#,
    );
    let symbols = UnitSymbols::for_core(Some(&core));
    let file = SourceFile::new(
        "entry.plumb",
        r#"
def x: Scalar[furlong.distance, pace, 1] = 2 furlong/s
artifact data: Table[1e-8 furlong, 1/pace] from "raw.json"
theory demo {
  param length in [1, 2] furlong
}
"#,
    );
    for source in [&core, &file] {
        let parsed = symbols.parse(source);
        assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
        let canonical = SourceFile::new("formatted", format(&parsed.module, source));
        let reparsed = symbols.parse(&canonical);
        assert!(
            reparsed.diagnostics.is_empty(),
            "{:?}",
            reparsed.diagnostics
        );
        assert_eq!(dump(&parsed.module), dump(&reparsed.module));
    }
    let parsed = symbols.parse(&file);
    let ItemKind::Def(def) = &parsed.module.items[0].kind else {
        panic!()
    };
    let Some(Type::Named { args, .. }) = &def.ty else {
        panic!()
    };
    assert!(matches!(&args[0], TypeArg::Name(path) if path.dotted() == "furlong.distance"));
    assert!(matches!(&args[1], TypeArg::Unit(_)));

    for (text, equivalent) in [
        ("2furlong", "2 km"),
        ("2 /furlong", "2 /km"),
        ("2 1/furlong", "2 1/km"),
        ("2 / furlong", "2 / km"),
        ("2 /furlong(x)", "2 /km(x)"),
        ("2 /furlong.distance", "2 /km.distance"),
        ("2 furlong^2/s", "2 km^2/s"),
    ] {
        let (expr, diagnostics) = symbols.parse_expr(&SourceFile::new("quantity", text));
        assert!(diagnostics.is_empty(), "{text}: {diagnostics:?}");
        assert_eq!(
            dump_expr(&expr),
            expression(equivalent).replace("km", "furlong")
        );
    }
    assert_eq!(expression("2 /furlong"), "(/ 2 furlong)");
    let unknown = SourceFile::new("quantity", "1 furlong");
    assert_eq!(parse_expr(&unknown).1[0].code, Code::UnknownUnit);
    let phantom = SourceFile::new("quantity", "1 phantom");
    assert_eq!(symbols.parse_expr(&phantom).1[0].code, Code::UnknownUnit);
}
