use plumb::check::MemoryStore;
use plumb::check::elaborate;
use plumb::domain::ConflictKind;
use plumb::domain::Disposition;
use plumb::domain::ExecutionState;
use plumb::domain::Finding;
use plumb::domain::Outcome;
use plumb::domain::RefusalReason;
use plumb::domain::UnresolvedReason;
use plumb::evaluate::claims::derivative::effective_parameters;
use plumb::evaluate::claims::symbolic::scaling_outputs;
use plumb::evaluate::claims::*;
use plumb::evaluate::num::Elementary;
use plumb::evaluate::num::Interval;
use plumb::evaluate::num::Jet6;
use plumb::evaluate::num::q_canonical;
use plumb::evaluate::num::q_from_str;
use plumb::evaluate::num::q_one;
use plumb::evaluate::num::q_rat;
use plumb::evaluate::num::q_zero;
use plumb::syntax::ast::BinOp;
use plumb::syntax::ast::ExprKind;
use plumb::syntax::parser::parse;
use plumb::syntax::parser::parse_expr;
use plumb::syntax::resolve::resolve_modules;
use plumb::syntax::span::SourceFile;
use std::cell::Cell;
use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::fmt::Write as _;

const ENTROPY: &str = include_str!("../../../../examples/gravity/black_hole_entropy.plumb");
const BAO: &str = include_str!("../../../../examples/cosmology/desi_bao.plumb");

fn findings(source: &str) -> BTreeMap<String, Finding> {
    let source = SourceFile::new("claim_test.plumb", source);
    let parsed = parse(&source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let (resolved, diags) = resolve_modules(&[parsed.module]);
    assert!(diags.is_empty(), "{diags:?}");
    let (program, diags) = elaborate(resolved, &[source], &MemoryStore::default());
    assert!(
        diags
            .iter()
            .all(|d| d.severity != plumb::syntax::diag::Severity::Error),
        "{diags:?}"
    );
    program
        .resolved
        .claims
        .iter()
        .filter(|(name, _)| program.resolved.entry_obligations.contains(*name))
        .map(|(name, claim)| (name.clone(), evaluate_claim(&program, claim)))
        .collect()
}

fn assert_class(finding: &Finding, expected: &str) {
    assert_eq!(finding.disposition.class_key(), expected, "{finding:?}");
    if expected == "blocked" {
        assert_eq!(finding.execution, ExecutionState::NotRun);
    } else {
        assert_eq!(finding.execution, ExecutionState::Completed);
    }
    for value in finding.measures.values() {
        match value {
            plumb::domain::Measure::Text(s) => assert_eq!(q_canonical(&q_from_str(s).unwrap()), *s),
            plumb::domain::Measure::Interval(bound) => assert!(bound.rationals().is_some()),
        }
    }
}

fn assert_conflict(finding: &Finding, expected: ConflictKind) {
    assert!(
        matches!(&finding.disposition, Disposition::Evaluated { outcome: Outcome::Conflict { kind, method: ANALYTIC, .. } } if *kind == expected),
        "{finding:?}"
    );
}

fn assert_unresolved(finding: &Finding, expected: UnresolvedReason) {
    assert!(
        matches!(&finding.disposition, Disposition::Evaluated { outcome: Outcome::Unresolved { reason, .. } } if *reason == expected),
        "{finding:?}"
    );
}

fn changed(source: &str, from: &str, to: &str) -> String {
    assert!(source.contains(from), "missing source text {from:?}");
    source.replacen(from, to, 1)
}

#[test]
fn small_claim_measures_keep_relative_precision_and_enclose_both_signs() {
    let results = findings(
        "claim positive : pi * 1e-9 > 0\n  by interval_enclosure\nclaim negative : -pi * 1e-9 > 0\n  by interval_enclosure",
    );
    let positive = Interval::pi().mul(&Interval::point(q_from_str("1e-9").unwrap()));
    assert_class(&results["positive"], "conditional_result");
    assert_conflict(&results["negative"], ENCLOSURE);
    for (name, expected) in [("positive", positive.clone()), ("negative", positive.neg())] {
        let m = &results[name].measures;
        let (lo, hi) = m["value"].as_interval().unwrap().rationals().unwrap();
        assert!(lo <= expected.lo && hi >= expected.hi);
        assert!(hi - lo < q_from_str("1e-20").unwrap());
    }
}

fn checked_math(source: &str) -> BTreeMap<String, Finding> {
    use plumb::check::check;
    use plumb::syntax::parser::format;
    let file = SourceFile::new("math.plumb", source);
    let canonical = format(&parse(&file).module, &file);
    let formatted = SourceFile::new("math.plumb", canonical);
    let store = MemoryStore::default();
    let report = check(&[file], &store);
    assert!(!report.ir_sha256.is_empty(), "{:?}", report.diagnostics);
    let hash = report.ir_sha256;
    assert_eq!(hash.len(), 64);
    assert_eq!(hash, check(&[formatted], &store).ir_sha256);
    findings(source)
}

fn rejects_math(source: &str) {
    let file = SourceFile::new("invalid.plumb", source);
    let report = plumb::check::check(&[file], &MemoryStore::default());
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.severity == plumb::syntax::diag::Severity::Error)
    );
}

#[test]
fn principal_function_contract() {
    let result = checked_math(
        "claim lower : forall x in [-1,1], cosh(x) >= 1 by interval_enclosure
claim wrong : cosh(0) == 0 by interval_enclosure
claim principal : atan(1) == 45 deg by exact_rational
claim endpoints : acos(-1) - asin(1) == 90 deg by exact_rational
claim outside : asin(2) == 0 deg by interval_enclosure",
    );
    for key in ["lower", "principal", "endpoints"] {
        assert_class(&result[key], "conditional_result");
    }
    assert_class(&result["wrong"], "conflict");
    assert_class(&result["outside"], "unresolved");
    assert!(
        Elementary::Asin
            .jet(&Jet6::var(Interval::from_int(1)))
            .is_none()
    );
    rejects_math("def bad = cosh(1 rad)");
}

#[test]
fn circular_contract() {
    let result = checked_math(
        "claim small : 0.0000048 < sin(1 arcsec) < 0.0000049 by interval_enclosure
claim wrong : sin(1 arcsec) > 0.5 by interval_enclosure
claim axis : sin(90 deg) + cos(0 rad) == 2 by interval_enclosure
claim pole : forall a in [89 deg,91 deg], tan(a) < 100000 by interval_enclosure",
    );
    for key in ["small", "axis"] {
        assert_class(&result[key], "conditional_result");
    }
    assert_class(&result["wrong"], "conflict");
    assert_class(&result["pole"], "unresolved");
    rejects_math("def bad = sin(1)");
}

#[test]
fn scaling_preserves_transcendental_domains_before_cancellation() {
    let f = checked_math(
        "def ident(x : 1) = x
claim pole : forall s in [0,180], invariant ident under (x) -> (x + 0*tan(s*1 deg)) by exact_scaling
claim clear : forall s in [0,20], invariant ident under (x) -> (x + 0*tan(s*1 deg)) by exact_scaling
claim shift : forall s in [0,20], invariant ident under (x) -> (x + sin(s*1 deg)) by exact_scaling",
    );
    assert_class(&f["pole"], "unresolved");
    assert_class(&f["clear"], "conditional_result");
    assert_class(&f["shift"], "conflict");
}

#[test]
fn guarded_rewrite_contract() {
    let result = checked_math(
        "claim inverse : forall x in (0,3], exp(ln(x)) == x by exact_symbolic
claim logexp : forall x in (-inf,inf), ln(exp(x)) == x by exact_symbolic
claim power : forall x in (0,3], ln(x^3) == 3 * ln(x) by exact_symbolic
claim squared : forall x in [0,3], sqrt(x)^2 == x by exact_symbolic
claim root : forall x in [-2,2], sqrt(x^2) == abs(x) by exact_symbolic
claim wrong : forall x in [1,3], exp(ln(x)) == x + 1 by exact_symbolic
claim crossing : forall x in [-2,2], ln(x^2) == 2*ln(x) by exact_symbolic
claim negative : forall x in [-2,2], sqrt(x)^2 == x by exact_symbolic
claim singular : forall x in [0,2], sqrt(x)^(-2) * x == 1 by exact_symbolic",
    );
    for key in ["inverse", "logexp", "power", "squared", "root"] {
        assert_class(&result[key], "conditional_result");
    }
    assert_class(&result["wrong"], "conflict");
    for key in ["crossing", "negative", "singular"] {
        assert_class(&result[key], "unresolved");
    }
}

#[test]
fn derivative_contract() {
    let result = checked_math(
        "def slope(u : 1) = deriv(u,u^2)
def mixed(x : 1, y : 1) = deriv(y, deriv(x,x^2 * y^3))
def alias(x : 1) = let y = x*x in deriv(x,y)
def kink(x : 1) = deriv(x,abs(x))
def corner(x : 1) = deriv(x,if x < 0 then -x else x)
def hole(x : 1) = deriv(x,x/x)
def moving(x : 1) = deriv(x,integral(z in range(0,x),exp(z)))
def area(x : 1) = deriv(x,integral(z in range(0,x),z^2))
def growth(x : 1) = deriv(x,integral(z in range(0,1),exp(x*z)))
def peak(x : 1) = deriv(x,max(x^2,1))
def dip(x : 1) = deriv(x,min(x^2,1))
def shadow(x : 1) = deriv(x,integral(x in range(0,1),exp(x)))
def spread(x : 1) = deriv(x,integral(z in range(0,1),sqrt(x*z)))
claim correct : slope(3) == 6 by exact_rational
claim wrong : slope(3) == 9 by exact_rational
claim integrated : area(3) == 9 by exact_rational
claim partial : mixed(2,3) == 108 by exact_rational
claim aliased : alias(3) == 6 by exact_rational
claim angle : forall a in [0 deg,20 deg], deriv(a,sin(a)) * 1 rad == cos(a) by exact_symbolic
claim at_kink : kink(0) == 0 by interval_enclosure
claim at_corner : corner(0) == 1 by interval_enclosure
claim at_hole : hole(0) == 0 by exact_symbolic
claim moving_limit : 2.718 < moving(1) < 2.719 by interval_enclosure
claim under_integral : 0.499 < growth(0) < 0.501 by interval_enclosure
claim under_integral_wrong : growth(0) > 0.501 by interval_enclosure
claim beyond_peak : peak(2) == 4 by exact_rational
claim below_peak : peak(1/2) == 0 by exact_rational
claim at_peak : peak(1) == 2 by interval_enclosure
claim below_dip : dip(1/2) == 1 by exact_rational
claim beyond_dip : dip(2) == 0 by exact_rational
claim at_dip : dip(1) == 2 by interval_enclosure
claim shadowed : shadow(1) == 0 by interval_enclosure
claim spread_at_zero : spread(0) > 0 by interval_enclosure",
    );
    for k in [
        "correct",
        "integrated",
        "partial",
        "aliased",
        "angle",
        "moving_limit",
        "under_integral",
        "beyond_peak",
        "below_peak",
        "below_dip",
        "beyond_dip",
        "shadowed",
    ] {
        assert_class(&result[k], "conditional_result");
    }
    for k in ["wrong", "under_integral_wrong"] {
        assert_class(&result[k], "conflict");
    }
    for k in ["at_kink", "at_corner", "at_hole", "at_peak", "at_dip"] {
        assert_class(&result[k], "unresolved");
    }
    assert!(matches!(
        result["spread_at_zero"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::DomainViolation,
            ..
        }
    ));
    rejects_math("def bad(x : 1) = let y = x in deriv(y,y)");
    rejects_math("def bad = deriv(3,2)");
}

#[test]
fn piecewise_contract() {
    let result = checked_math(
        "def root(x : 1) = if x >= 0 then sqrt(x) else sqrt(-x)
claim on_box : forall x in [-4,9], 0 <= root(x) <= 3 by interval_enclosure
claim boundary : (if 0 < 0 then 2 else 1) == 2 by exact_rational",
    );
    assert_class(&result["on_box"], "conditional_result");
    assert_class(&result["boundary"], "conflict");
    rejects_math("def bad = if 1 then 1 else 2");
    rejects_math("def bad = if 1 < 2 then 1 deg else 2 m");
}

#[test]
fn named_boolean_predicates_keep_exact_verdicts_guards_and_premises() {
    let result = findings(
        r#"assumption math.context: mathematical "A declared premise."
  states 1 == 1
table values(v)
  | first => 2
  | second => 3
def pure(a,b) = a == b
def same(a,b) = pure(a,b) and not (a < 0)
def different(a,b) = not pure(a,b)
def guarded(a,b) when a > 0 = pure(a,b)
def numeric(a) = a
def shadowed(pure) = pure
claim pass: pure(5,5) assuming math.context by exact_rational
claim conflict: pure(5,6) by exact_rational
claim nested: same(5,5) and different(5,6) by exact_rational
claim each_row: forall r in values, pure(r["v"],r["v"]) by exact_rational
claim guarded_pass: guarded(5,5) by exact_rational
claim guarded_refusal: guarded(-1,-1) by exact_rational
claim numeric_refusal: numeric(1) by exact_rational
claim shadowed_refusal: shadowed(1) by exact_rational
claim quantified_limit: forall x in [0,1], pure(x,x) by exact_rational"#,
    );
    for name in ["pass", "nested", "each_row", "guarded_pass"] {
        assert_class(&result[name], "conditional_result");
    }
    assert!(matches!(
        result["pass"].disposition,
        Disposition::Evaluated {
            outcome: Outcome::ConditionalResult {
                method: ANALYTIC,
                ..
            }
        }
    ));
    assert!(result["pass"].assumptions.contains("math.context"));
    assert_conflict(&result["conflict"], EXACT);
    assert!(matches!(
        result["guarded_refusal"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::DomainViolation,
            ..
        }
    ));
    for name in ["numeric_refusal", "shadowed_refusal", "quantified_limit"] {
        assert_unresolved(&result[name], UnresolvedReason::OptimizerInconclusive);
    }
    rejects_math(
        "def first() = second()\ndef second() = first()\nclaim cycle: first() by exact_rational",
    );
}

#[test]
fn predicate_truth_values_do_not_become_numbers() {
    let result = findings(
        r#"def equal(x, y) = x == y
def alias = equal(2, 2)
def first(x, y) = x
claim bool_alias: alias by exact_rational
claim numeric_alias: alias + 1 == 2 by exact_rational
claim numeric_inline: 0 - (1 < 3) == -1 by exact_rational
claim nested: equal(equal(2, 2), 1) by exact_rational
claim unused: first(1, equal(2, 2)) == 1 by exact_rational
claim numeric_compound: (equal(2, 2) and equal(3, 3)) == 1 by exact_rational"#,
    );
    assert_class(&result["bool_alias"], "conditional_result");
    for name in [
        "numeric_alias",
        "numeric_inline",
        "nested",
        "unused",
        "numeric_compound",
    ] {
        assert_unresolved(&result[name], UnresolvedReason::OptimizerInconclusive);
    }
}

#[test]
fn shared_named_predicate_definitions_obey_the_claim_work_limit() {
    let mut source = String::from("def p0() = 1 == 1\n");
    for level in 1..=45 {
        writeln!(
            source,
            "def p{level}() = p{}() and p{}()",
            level - 1,
            level - 1
        )
        .unwrap();
    }
    source.push_str("claim deep: p45() by exact_rational\n");
    assert_unresolved(&findings(&source)["deep"], UnresolvedReason::WorkLimit);
}

#[test]
fn lets_share_values_in_each_numeric_environment() {
    let mut body = String::from("let y0 = sin(x) in ");
    for n in 1..=26 {
        write!(body, "let y{n} = y{} + y{} in ", n - 1, n - 1).unwrap();
    }
    let source = format!(
        "claim doubled : forall x in [0 deg,90 deg], ({body}y26) <= 67108864 by interval_enclosure"
    );
    assert_class(&checked_math(&source)["doubled"], "conditional_result");
}

#[test]
fn let_contract() {
    let result = checked_math("def outer = 3
claim shadow : (let outer = outer + 1 in let outer = outer * outer in outer + outer) == 32 by exact_rational
claim unused : (let y = 1 / 0 in 7) == 7 by exact_rational
claim wrong : (let y = 2 in y * y) == 8 by exact_rational");
    for key in ["shadow", "unused"] {
        assert_class(&result[key], "conditional_result");
    }
    assert_class(&result["wrong"], "conflict");
    rejects_math("def bad = let y = y in y");
    rejects_math("def bad = let y = 1 deg in y + 3 m");
}

#[test]
fn degree_contract() {
    let result = checked_math(
        "claim degree : 1 deg == 3600 arcsec by exact_rational
claim wrong : 1 deg == 60 arcsec by exact_rational
claim halfturn : 180 deg == pi * 1 rad by exact_symbolic
claim angles : forall a in [0 deg, 90 deg], a >= 0 deg by exact_symbolic",
    );
    for key in ["degree", "halfturn", "angles"] {
        assert_class(&result[key], "conditional_result");
    }
    assert_class(&result["wrong"], "conflict");
    rejects_math("def bad = exp(1 deg)");
}

#[test]
fn parsec_is_the_transcendental_iau_unit() {
    let results = findings(
        "def distance_from_mu(mu : mag) : Mpc = 10^((mu - 25 mag) / (5 mag)) * 1 Mpc
claim rounded : 1 pc == 30856775814913673 m
  by interval_enclosure
claim above : 30856775814913672 m < 1 pc
  by interval_enclosure
claim below : 1 pc < 30856775814913673 m
  by interval_enclosure
claim iau_strict : (648000 / pi * 149597870700 m) < 1 pc
  by interval_enclosure
claim iau_equal : 648000 / pi * 149597870700 m == 1 pc
  by exact_symbolic
claim cancel_pi : 1 pc * pi == 648000 AU
  by exact_rational
claim inverse_pi : 648000 AU / pi == 1 pc
  by exact_rational
claim squared_pi : 1 Mpc^2 * pi^2 == (648000000000 AU)^2
  by exact_rational
claim wrong_au : 1 pc * pi == 647999 AU
  by exact_rational
claim uncancelled_pi : 1 pc * pi^2 == 648000 AU
  by exact_rational
claim mega : 1 Mpc == 1000000 pc
  by exact_rational
claim ladder : distance_from_mu(25 mag) == 1 Mpc
  by exact_rational
claim hubble : 70 km/s/Mpc * 1 Mpc == 70 km/s
  by exact_rational
claim ratio : 7.576 Mpc / 1 Mpc == 7.576
  by exact_rational
",
    );
    assert_conflict(&results["rounded"], ENCLOSURE);
    assert_conflict(&results["wrong_au"], EXACT);
    for name in [
        "above",
        "below",
        "iau_equal",
        "cancel_pi",
        "inverse_pi",
        "squared_pi",
        "mega",
        "ladder",
        "hubble",
        "ratio",
    ] {
        assert_class(&results[name], "conditional_result");
    }
    assert_unresolved(&results["iau_strict"], UnresolvedReason::BoundTooLoose);
    assert_unresolved(
        &results["uncancelled_pi"],
        UnresolvedReason::OptimizerInconclusive,
    );
    assert_eq!(results["ratio"].measures["value"], "947/125");
}

#[test]
fn quadratic_minimum_can_occur_at_a_non_probe_critical_point() {
    let source = "claim generic : forall x in [-1, 1], forall y in [0, inf), (y - 3/7)^2 + (x - 2/7)^4 - 1/9 >= -1/9\n  by sos_certificate";
    let result = &findings(source)["generic"];
    assert_class(result, "conditional_result");
    assert_eq!(result.measures["minimum"], "-1/9");

    let source = "claim generic : forall x in [-1, 1], forall y in [0, inf), y^2 + x * y + x^2 >= 0\n  by sos_certificate";
    let result = &findings(source)["generic"];
    assert_class(result, "conditional_result");
    assert_eq!(result.measures["minimum"], "0");
}

const FLAT_DEFS: &str = "
def I_ruler(z : Dimensionless, Omega_m : Dimensionless, r_d : Mpc) = integral(u in range(0, z), r_d / (1 Mpc) / E_flat(u, Omega_m))
def I_rate(z : Dimensionless, Omega_m : Dimensionless, H0 : km/s/Mpc) = integral(u in range(0, z), H0 / (1 km/s/Mpc) / E_flat(u, Omega_m))
def I_product(z : Dimensionless, Omega_m : Dimensionless, H0 : km/s/Mpc, r_d : Mpc) = integral(u in range(0, z), H0 * r_d / (1 km/s) / E_flat(u, Omega_m))
";

fn with_flat_defs(arm: &str) -> String {
    let source = format!("{BAO}{FLAT_DEFS}");
    changed(&source, "c * I_flat(z, Omega_m) / (H0 * r_d)", arm)
}

#[test]
fn scaling_treats_integrals_free_of_scaled_symbols_as_invariant_atoms() {
    let source = format!("{BAO}{FLAT_DEFS}");
    let program = {
        let file = SourceFile::new("claim_test.plumb", source.as_str());
        let (resolved, _) = resolve_modules(&[parse(&file).module]);
        elaborate(resolved, &[file], &MemoryStore::default()).0
    };
    let expand = Expand {
        typed_tables: None,
        artifacts: None,
        share_lets: false,
        candidate_only: false,
        exact_pi: false,
        check_arguments: Cell::new(false),
        program: &program.resolved,
        bindings: Symbols::new(),
        parameter_bindings: None,
        nodes: Cell::new(MAX_LOWERING_NODES),
        definitions: Cell::new(MAX_DEF_EXPANSIONS),
        exhausted: Cell::new(None),
        guards: GuardChecks::default(),
        track_ranges: false,
    };
    let target = parse_expr(&SourceFile::new(
        "target.plumb",
        "flat_flrw_free_ruler.bao_ratios",
    ))
    .0;
    let ExprKind::Name(target) = target.kind else {
        panic!("expected a name");
    };
    let outputs = scaling_outputs(&expand, &target, Symbols::new()).unwrap();
    assert!(outputs[0].1.contains_integral(), "{:?}", outputs[0]);

    assert_class(
        &findings(&source)["free_ruler_scaling"],
        "conditional_result",
    );
}

#[test]
fn asymptotic_cancellation_requires_an_eventually_defined_remainder() {
    let results = findings(
        "claim well_defined : as x -> inf, 0 * mod(x, x - 1) -> 0 by asymptotic_ratio
claim wrong : as x -> inf, 0 * mod(x, x - 1) -> 1 by asymptotic_ratio
claim undefined : as x -> inf, 0 * mod(x, x - x) -> 0 by asymptotic_ratio",
    );
    assert_class(&results["well_defined"], "conditional_result");
    assert_conflict(&results["wrong"], EXACT);
    assert_unresolved(
        &results["undefined"],
        UnresolvedReason::OptimizerInconclusive,
    );
}

#[test]
fn symbolic_identity_handles_seeded_polynomials_and_radical_fields() {
    for seed in 1..=32 {
        let (a, b) = (seed - 17, (seed * 13 % 19) - 7);
        let source = format!(
            "def affine(u : Dimensionless) = ({a}) * u + ({b})\nclaim identity : forall x in [-1, 1], affine(x)^2 == ({a})^2 * x^2 + 2 * ({a}) * ({b}) * x + ({b})^2\n  by exact_symbolic"
        );
        assert_class(&findings(&source)["identity"], "conditional_result");
        let broken = changed(&source, &format!("+ ({b})^2"), &format!("+ ({b})^2 + 1"));
        assert_conflict(&findings(&broken)["identity"], EXACT);
    }
    let source = r#"claim radicals : 1 / sqrt(2) + sqrt(8) == 5 * sqrt(2) / 2
  by exact_symbolic

claim rational_function : forall x in [0, inf), (x * sqrt(x / (1 + x)))^2 == x^3 / (1 + x)
  by exact_symbolic

claim undefined_identity : forall x in [0, inf), x / x == 1
  by exact_symbolic
"#;
    let result = findings(source);
    assert_class(&result["radicals"], "conditional_result");
    assert_class(&result["rational_function"], "conditional_result");
    assert_class(&result["undefined_identity"], "unresolved");
}

#[test]
fn unit_coefficients_preserve_radicals_and_rational_bit_limits() {
    let mul = |a, b| Scalar::binary(BinOp::Mul, a, b);
    let normalize = |s| Ratio::of(&s).map(|ratio| ratio.expression());
    let root = Scalar::Call(Function::Sqrt, vec![Scalar::int(2)]);
    let scaled = mul(Scalar::Number(q_rat(-3, 7)), root.clone());
    for expr in [mul(root.clone(), scaled.clone()), mul(scaled, root)] {
        assert_eq!(normalize(expr), Some(Scalar::Number(q_rat(-6, 7))));
    }

    let x = Scalar::Variable("x".into());
    for (shift, fits) in [(65_535usize, true), (65_536, false)] {
        let q = plumb::evaluate::num::Q::from_integer(num_bigint::BigInt::from(1u8) << shift);
        for coefficient in [q.clone(), q.recip()] {
            let c = Scalar::Number(coefficient);
            let expected = fits.then(|| mul(c.clone(), x.clone()));
            assert_eq!(normalize(mul(c.clone(), x.clone())), expected);
            assert_eq!(normalize(mul(x.clone(), c)), expected);
        }
    }
}

#[test]
fn exact_quadrature_integrates_each_monomial_with_oriented_limits() {
    let source = r#"def integrate(lo : Dimensionless, hi : Dimensionless) =
  integral(u in range(lo, hi), u^4 + 2 * u - 1)

claim reverse : integrate(2, -1) == -33/5
  by exact_quadrature

claim singular : integral(u in range(-1, 1), u / u) == 2
  by exact_quadrature
"#;
    let result = findings(source);
    assert_class(&result["reverse"], "conditional_result");
    assert_eq!(result["reverse"].measures["value"], "-33/5");
    assert_class(&result["singular"], "unresolved");
}

#[test]
fn certified_root_encloses_one_root_per_parameter_assignment() {
    let result = checked_math(
        r#"def geometry(p : Dimensionless) =
  certified_root(x in range(1, 2), x^6 + p*x^3 - 18)
claim box : forall p in [1, 2], 1.4 < geometry(p) < 1.7
  by interval_enclosure
claim wrong : forall p in [1, 2], geometry(p) < 1.4
  by interval_enclosure
claim decreasing : 1.41421356237 m < certified_root(x in range(1 m, 2 m), 2 m^2 - x^2) < 1.41421356238 m
  by interval_enclosure
claim boundary : certified_root(x in range(1 m, 2 m), x - 1 m) == 1 m
  by interval_enclosure
claim no_bracket : certified_root(x in range(1, 2), x - 3) < 2
  by interval_enclosure
claim unordered : certified_root(x in range(2, 1), x - 1.5) < 2
  by interval_enclosure
claim multiple : certified_root(x in range(-2, 2), x^3 - x) < 2
  by interval_enclosure
claim discontinuous : certified_root(x in range(0, 1), if x < 0.5 then x - 1 else x + 1) < 1
  by interval_enclosure"#,
    );
    for name in ["box", "decreasing", "boundary"] {
        assert_class(&result[name], "conditional_result");
    }
    assert_conflict(&result["wrong"], ENCLOSURE);
    for name in ["no_bracket", "unordered", "multiple", "discontinuous"] {
        assert_class(&result[name], "unresolved");
    }
    rejects_math(
        "claim units : certified_root(x in range(1 m, 2 s), x) > 0 m by interval_enclosure",
    );
    rejects_math(
        "claim bracket : certified_root(x in range(1, 2, 3), x) > 0 by interval_enclosure",
    );
}

#[test]
fn exhausted_claim_budgets_name_the_limit() {
    let mut source = String::from("def f0(x : Dimensionless) = x\n");
    for i in 1..=18 {
        let prev = i - 1;
        source.push_str(&format!(
            "def f{i}(x : Dimensionless) = f{prev}(2 * x + 1) + f{prev}(2 * x)\n"
        ));
    }
    source.push_str(
        r#"claim light : f2(0) > 5
  by interval_enclosure
claim wrong : f2(0) > 7
  by interval_enclosure
claim calls : f18(0) > -1
  by interval_enclosure
claim small_fold : sum(i in range(0, 100), sum(j in range(0, 100), i * j)) > 0
  by exact_rational
claim large_fold : sum(i in range(0, 1000), sum(j in range(0, 1000), i * j)) > 0
  by exact_rational"#,
    );
    let result = findings(&source);
    for name in ["light", "small_fold"] {
        assert_class(&result[name], "conditional_result");
    }
    assert_conflict(&result["wrong"], ENCLOSURE);
    for (name, limit) in [
        ("calls", "more than 4096 definition calls"),
        ("large_fold", "evaluation budget of 750000 expression steps"),
    ] {
        assert_unresolved(&result[name], UnresolvedReason::WorkLimit);
        assert!(
            format!("{:?}", result[name]).contains(limit),
            "{:?}",
            result[name]
        );
    }
}

#[test]
fn claim_nesting_and_box_limits_name_the_limit() {
    let mut source = String::from("def d0 = 1\n");
    for k in 1..=3 {
        let mut e = format!("d{}", k - 1);
        for _ in 0..60 {
            e = format!("({e} + 0)");
        }
        source.push_str(&format!("def d{k} = {e}\n"));
    }
    source.push_str(
        r#"claim short_chain : d1 > 0
  by interval_enclosure
claim long_chain : d3 > 0
  by interval_enclosure
claim separated : forall x in [0, 1], forall y in [0, 1], (x - y)^2 + 1 > 0
  by interval_enclosure
claim negative : forall x in [0, 1], forall y in [0, 1], (x - y)^2 + 1 < 0
  by interval_enclosure
claim touching : forall x in [0, 1], forall y in [0, 1], (x - y)^2 > 0
  by interval_enclosure"#,
    );
    let result = findings(&source);
    for name in ["short_chain", "separated"] {
        assert_class(&result[name], "conditional_result");
    }
    assert_conflict(&result["negative"], ENCLOSURE);
    for (name, limit) in [
        ("long_chain", "deeper than 128 levels"),
        ("touching", "limit of 1024 parameter cells"),
    ] {
        assert_unresolved(&result[name], UnresolvedReason::WorkLimit);
        assert!(
            format!("{:?}", result[name]).contains(limit),
            "{:?}",
            result[name]
        );
    }
}

#[test]
fn certified_root_differentiates_under_constant_limit_integrals() {
    let result = checked_math(
        r#"def located(p : Dimensionless) =
  certified_root(x in range(1/2, 2), integral(t in range(0, 1), exp(x * t)) - p)
claim point : 1.2564312086 < located(2) < 1.2564312087
  by interval_enclosure
claim box : forall p in [2, 201/100], 1.25 < located(p) < 1.27
  by interval_enclosure
claim wrong : located(2) > 1.3
  by interval_enclosure
claim moving : certified_root(x in range(1/2, 2), integral(t in range(0, x), exp(t)) - 2) < 2
  by interval_enclosure
claim moving_let : certified_root(x in range(1/2, 2), let u = 2 * x in integral(t in range(0, u), exp(t)) - 2) < 2
  by interval_enclosure"#,
    );
    for name in ["point", "box"] {
        assert_class(&result[name], "conditional_result");
    }
    assert_conflict(&result["wrong"], ENCLOSURE);
    for name in ["moving", "moving_let"] {
        assert_class(&result[name], "blocked");
        assert!(
            matches!(
                &result[name].disposition,
                Disposition::Blocked { reason: RefusalReason::Unsupported, detail, .. }
                    if detail.contains("limits move with the root variable")
            ),
            "{:?}",
            result[name]
        );
    }
}

#[test]
fn positive_fractional_powers_include_the_zero_endpoint() {
    let result = findings(
        r#"claim power : forall x in [0, 1], 0 <= x^(87/10) <= 1
  by interval_enclosure
claim exponent_box : forall p in [8, 9], 0^p == 0
  by interval_enclosure
claim wrong : forall x in [0, 1], x^(87/10) < 0
  by interval_enclosure
claim negative_base : forall x in [-1, 1], x^(87/10) <= 1
  by interval_enclosure
claim singular : forall x in [0, 1], x^(-87/10) >= 1
  by interval_enclosure
claim age : 0.07 < integral(a in range(0, 1), a^(87/10) / sqrt(1 + a^3)) < 0.11
  by certified_quadrature"#,
    );
    for name in ["power", "exponent_box", "age"] {
        assert_class(&result[name], "conditional_result");
    }
    assert_conflict(&result["wrong"], ENCLOSURE);
    for name in ["negative_base", "singular"] {
        assert_class(&result[name], "unresolved");
    }
}

#[test]
fn certified_quadrature_separates_nearby_values() {
    let source = r#"theory flat_flrw {
  param Omega_m : Dimensionless
  def E(z : Dimensionless) = sqrt(Omega_m * (1 + z)^3 + 1 - Omega_m)
  def distance(z_s : Dimensionless) = integral(z in range(0, z_s), 1 / E(z))
}

claim eds : flat_flrw.distance(3) == 1
  at Omega_m = 1
  by certified_quadrature

claim empty : flat_flrw.distance(2) == 2
  at Omega_m = 0
  by certified_quadrature

claim close : abs(flat_flrw.distance(1) - 0.7714270664) <= 1e-9
  at Omega_m = 0.3
  by certified_quadrature
"#;
    let baseline = findings(source);
    for result in baseline.values() {
        assert_class(result, "conditional_result");
    }
    assert_eq!(
        baseline["empty"].measures["value"]
            .as_interval()
            .unwrap()
            .lo,
        "2"
    );
    assert_eq!(
        baseline["empty"].measures["value"]
            .as_interval()
            .unwrap()
            .hi,
        "2"
    );
    assert!(
        matches!(&baseline["eds"].disposition, Disposition::Evaluated { outcome: Outcome::ConditionalResult { detail, .. } } if detail.contains("enclosures overlap"))
    );
    let separation = baseline["eds"].measures["equality.0.max_separation"]
        .as_rational()
        .unwrap();
    let tolerance = baseline["eds"].measures["equality.0.tolerance"]
        .as_rational()
        .unwrap();
    assert!(separation > q_zero() && separation <= tolerance);
    let (lo, hi) = baseline["eds"].measures["value"]
        .as_interval()
        .unwrap()
        .rationals()
        .unwrap();
    assert!(lo <= q_one() && hi >= q_one() && hi - lo <= q_rat(1, 1_000_000_000));
    let bad = findings(&changed(source, "0.7714270664", "0.7714270684"));
    assert_conflict(&bad["close"], ENCLOSURE);
    let bad = findings(&changed(
        source,
        "distance(3) == 1",
        "distance(3) == 101/100",
    ));
    assert_conflict(&bad["eds"], ENCLOSURE);
}

#[test]
fn quantifier_alternation_requires_more_than_a_point_witness() {
    let result = findings(
        r#"claim mixed_witness : exists x in [0, 1], forall y in [0, 1], y == x
  witness x = 0, y = 0
  by exact_witness

claim mixed_symbolic : forall x in [0, 1], exists y in [0, 1], y == x
  by exact_symbolic

claim existential : exists x in [0, 1], exists y in [0, 1], y == x
  witness x = 0, y = 0
  by exact_witness
"#,
    );
    for claim in ["mixed_witness", "mixed_symbolic"] {
        assert_unresolved(&result[claim], UnresolvedReason::OptimizerInconclusive);
    }
    assert_class(&result["existential"], "conditional_result");
}

#[test]
fn bounded_remainder_requires_an_affirmative_constant_bound() {
    let baseline = r#""|R(x)| <= M_R for all x >= X_0.""#;
    let name = "area_law_recovered";
    for rejected in [
        r#""|R(x)| <= x""#,
        r#""|R(x)| <= x^2""#,
        r#""We do NOT assume |R(x)| <= M_R""#,
        r#""The remainder R is bounded by x beyond X_0.""#,
        r#""The remainder is bounded by M_R.""#,
        r#""|R(x)| <= M_R for all x <= X_0.""#,
        r#""Unrestricted R, despite |R(x)| <= M_R.""#,
        r#""""#,
        "",
    ] {
        let source = changed(ENTROPY, baseline, rejected);
        assert!(
            matches!(
                findings(&source)[name].disposition,
                Disposition::Blocked {
                    reason: RefusalReason::MissingAssumption,
                    ..
                }
            ),
            "{rejected}"
        );
    }
    for accepted in [
        r#""The remainder R is bounded by M_R beyond X_0.""#,
        r#""|R(x)| ≤ 2 * M_R + 1 for all x >= X_0.""#,
    ] {
        assert_class(
            &findings(&changed(ENTROPY, baseline, accepted))[name],
            "conditional_result",
        );
    }
}

#[test]
fn scaling_checks_closed_zero_and_uses_the_flat_expansion_rate() {
    let result = findings(
        r#"import std.cosmology.flrw
def identity(x : Dimensionless) = x
def quotient(x : Dimensionless) = x / x
def rate(x : Dimensionless) = E_flat(0, x)

claim closed_zero : forall s in [0, 3], invariant identity under (x) -> (x * s / s)
  by exact_scaling

claim open_zero : forall s in (0, 3], invariant identity under (x) -> (x * s / s)
  by exact_scaling

claim output_zero : forall s in [0, 3], invariant quotient under (x) -> (x * s)
  by exact_scaling

claim flat_rate : forall s in [0, 3], invariant rate under (x) -> (x * s)
  by exact_scaling
"#,
    );
    for claim in ["closed_zero", "output_zero"] {
        assert!(matches!(
            result[claim].disposition,
            Disposition::Blocked {
                reason: RefusalReason::DomainViolation,
                ..
            }
        ));
    }
    assert_class(&result["open_zero"], "conditional_result");
    assert_class(&result["flat_rate"], "conditional_result");
}

#[test]
fn scaling_probes_integrals_that_read_a_scaled_symbol() {
    for arm in [
        "c * I_ruler(z, Omega_m, r_d) / (H0 * r_d)",
        "c * I_rate(z, Omega_m, H0) / (H0 * r_d)",
    ] {
        let result = findings(&with_flat_defs(arm));
        assert_conflict(&result["free_ruler_scaling"], EXACT);
    }
    let invariant_product = findings(&with_flat_defs(
        "c * I_product(z, Omega_m, H0, r_d) / (H0 * r_d)",
    ));
    assert_unresolved(
        &invariant_product["free_ruler_scaling"],
        UnresolvedReason::OptimizerInconclusive,
    );
}

#[test]
fn certified_quadrature_resolves_si_scale_integrals() {
    // Comoving distance to z = 1 in metres: c / H0 ~ 1.3e26 m, times 0.7714270664.
    let source = r#"theory flat_flrw {
  param Omega_m : Dimensionless
  param H0 : Hz
  def E(z : Dimensionless) = sqrt(Omega_m * (1 + z)^3 + 1 - Omega_m)
  def distance(z_s : Dimensionless) = integral(z in range(0, z_s), c / H0 / E(z))
}

claim metres : abs(flat_flrw.distance(1) - 1.0194754e26 m) <= 1e19 m
  at Omega_m = 0.3, H0 = 2.2685e-18 Hz
  by certified_quadrature
"#;
    let baseline = findings(source);
    assert_class(&baseline["metres"], "conditional_result");
    let (lo, hi) = baseline["metres"].measures["value"]
        .as_interval()
        .unwrap()
        .rationals()
        .unwrap();
    assert!(lo > q_from_str("1.0194e26").unwrap());
    assert!(&hi - &lo <= q_from_str("2e19").unwrap());

    // A tight bound at SI scale still refines to better than 1e-11 relative width.
    let tight = findings(
        &source
            .replace("1.0194754e26 m", "1.019475496637e26 m")
            .replace("<= 1e19 m", "<= 1e14 m"),
    );
    assert_class(&tight["metres"], "conditional_result");
    let (tight_lo, tight_hi) = tight["metres"].measures["value"]
        .as_interval()
        .unwrap()
        .rationals()
        .unwrap();
    assert!(&tight_hi - &tight_lo <= &tight_hi * q_from_str("1e-11").unwrap());

    let shifted = findings(&changed(source, "1.0194754e26 m", "1.0194854e26 m"));
    assert_conflict(&shifted["metres"], ENCLOSURE);
    // An integrand with a pole on the range is not enclosed at any scale.
    let singular = findings(&changed(source, "c / H0 / E(z)", "c / H0 / (z - 1/2)"));
    assert_class(&singular["metres"], "unresolved");
}

const UNITS: &str = r#"claim joule : 1 J == 1 N * 1 m
  by exact_rational
claim watt_second : 1 W * 1 s == 1 kg*m^2/s^2
  by exact_rational
claim pascal : 1 Pa * 1 m^3 == 1 J
  by exact_rational
claim coulomb : 1 C == 1 A * 1 s
  by exact_rational
claim volt : 1 V * 1 A == 1 W
  by exact_rational
claim ohm : 1 Ohm * 1 A == 1 V
  by exact_rational
claim tesla : 1 T * 1 A * 1 m == 1 N
  by exact_rational
claim electronvolt : 1 eV == 1.602176634e-19 C * 1 V
  by exact_rational
claim thermal_energy : k_B * 300 K == 4.141947e-21 J
  by exact_rational
claim molar_gas_constant : k_B * 6.02214076e23 / (1 mol) == 8.31446261815324 J/mol/K
  by exact_rational
claim small_lengths : 1 cm + 1 nm == 0.010000001 m
  by exact_rational
claim gram : 1000 g == 1 kg
  by exact_rational
claim gigayear : 1 Gyr == 1e9 yr
  by exact_rational
claim solar_mass_parameter : G * 1 Msun == 1.3271244e20 m^3/s^2
  by exact_rational
claim radian : 1 rad * 1 AU == 1 pc * 1 arcsec
  by exact_rational
claim parallax_distance : 1 AU / (1 mas / (1 rad)) == 1 kpc
  by exact_rational
claim full_turn : abs(2 * pi * 1 rad - 1296000 arcsec) <= 1e-12 arcsec
  by interval_enclosure
"#;

#[test]
fn broader_physical_units_convert_exactly() {
    let baseline = findings(UNITS);
    assert_eq!(baseline.len(), 17);
    for (name, result) in &baseline {
        assert_eq!(
            result.disposition.class_key(),
            "conditional_result",
            "{name}: {result:?}"
        );
    }
    for (from, to, claim) in [
        ("1 N * 1 m", "1 N * 1 cm", "joule"),
        ("== 1 A * 1 s", "== 1 A * 1 yr", "coulomb"),
        ("300 K", "301 K", "thermal_energy"),
        ("1000 g", "1001 g", "gram"),
        ("1e9 yr", "1e9 d", "gigayear"),
        ("1.3271244e20", "1.3271245e20", "solar_mass_parameter"),
        ("== 1 pc * 1 arcsec", "== 1 pc * 1 mas", "radian"),
        ("== 1 kpc", "== 1 pc", "parallax_distance"),
    ] {
        let wrong = findings(&changed(UNITS, from, to));
        assert_conflict(&wrong[claim], EXACT);
    }
    let wrong = findings(&changed(UNITS, "1296000 arcsec", "1296001 arcsec"));
    assert_conflict(&wrong["full_turn"], ENCLOSURE);
}

#[test]
fn mismatched_physical_dimensions_are_refused() {
    for (from, to) in [
        ("1 J == 1 N * 1 m", "1 J == 1 N + 1 m"),
        ("1 C == 1 A * 1 s", "1 C + 1 A == 1 A * 1 s"),
        ("1 V * 1 A == 1 W", "1 V * 1 A - 1 Ohm == 1 W"),
        ("k_B * 300 K ==", "k_B * 300 K + 1 mol =="),
        ("1 rad * 1 AU ==", "1 rad * 1 AU + 1 AU =="),
        ("1 T * 1 A * 1 m == 1 N", "1 T * 1 A * 1 m + 1 Pa == 1 N"),
    ] {
        let report = plumb::check::check(
            &[SourceFile::new("units.plumb", changed(UNITS, from, to))],
            &MemoryStore::default(),
        );
        let codes: Vec<_> = report.diagnostics.iter().map(|d| d.code).collect();
        assert_eq!(
            codes,
            [plumb::syntax::diag::Code::DimensionMismatch],
            "{to}"
        );
        assert!(report.findings.is_empty());
    }
}

#[test]
fn quadrature_without_an_integral_needs_an_exact_equality() {
    let result = findings(
        r#"claim approximation : sqrt(2) == 1.4142135623730950488016887
  by certified_quadrature

claim algebraic_identity : sqrt(8) == 2 * sqrt(2)
  by certified_quadrature
"#,
    );
    assert!(matches!(
        result["approximation"].disposition.class_key(),
        "conflict" | "unresolved"
    ));
    assert_class(&result["algebraic_identity"], "conditional_result");
}

#[test]
fn every_accept_clause_must_hold() {
    let result = findings(
        r#"claim rejected : 1 == 1
  accept 2 <= 3
  accept 0 == 1
  accept 4 == 4
  by exact_rational

claim accepted : 1 == 1
  accept 2 <= 3
  accept 4 == 4
  by exact_rational
"#,
    );
    assert_conflict(&result["rejected"], EXACT);
    assert_class(&result["accepted"], "conditional_result");
}

#[test]
fn oversized_expressions_decline_cleanly() {
    let mut source = String::from("def a0(x : Dimensionless) = x\n");
    for n in 1..=34 {
        let prev = n - 1;
        writeln!(
            source,
            "def a{n} (x : Dimensionless) = a{prev}(x) + a{prev}(x)"
        )
        .unwrap();
    }
    source.push_str("def p0(x : Dimensionless) = x\n");
    for n in 1..=8 {
        let prev = n - 1;
        writeln!(source, "def p{n} (x : Dimensionless) = p{prev}(x)^64").unwrap();
    }
    source.push_str(
            r#"claim expansion : forall x in [0, 1], a34(x) >= 0
  by exact_symbolic

claim polynomial : forall a in [0, 1], forall b in [0, 1], forall c in [0, 1], forall d in [0, 1], forall e in [0, 1], forall f in [0, 1], forall g in [0, 1], forall h in [0, 1], (a+b+c+d+e+f+g+h)^200 >= 0
  by exact_symbolic

claim exponent : exp(1e9) > 0
  by interval_enclosure

claim numeric_power : p8(2) > 0
  by exact_rational

claim exp_in_integral : integral(x in range(0, 1), exp(x + 1e9)) > 0
  by certified_quadrature
"#,
        );
    for result in findings(&source).values() {
        assert_class(result, "unresolved");
    }
    let atoms = ('a'..='h').map(|c| Scalar::Variable(c.to_string()));
    let sum = Scalar::balanced(BinOp::Add, atoms.collect()).unwrap();
    let poly = Ratio::of(&sum).unwrap().into_poly().unwrap();
    assert!(poly.pow(16).is_none());
}

#[test]
fn large_symbolic_table_fold_is_stack_safe() {
    let mut source = String::from("table data_rows (v)\n");
    for i in 0..60_000 {
        writeln!(source, "  | r{i} => 1").unwrap();
    }
    source.push_str(
        r#"claim total : forall x in [0, 1], sum(row in data_rows, row["v"] * x) == 60000 * x
  by exact_symbolic
"#,
    );
    assert_class(&findings(&source)["total"], "conditional_result");
}

#[test]
fn effective_reads_keep_only_the_candidates_parameter_after_simplification() {
    let source = SourceFile::new(
        "parameters.plumb",
        r#"
theory calibration {
  param knob in [0, 4]
}
theory baseline {
  param knob in [0, 4]
  def slopes = [knob, 0]
}
theory candidate extends baseline {
  def inherited = baseline.slopes[0]
  def cancelled = inherited - knob
  def length = len(baseline.slopes)
  def restricted = [0, 1 / knob][0]
  def foreign = calibration.knob
}
"#,
    );
    let parsed = parse(&source);
    assert!(parsed.diagnostics.is_empty(), "{:?}", parsed.diagnostics);
    let (program, diagnostics) = resolve_modules(&[parsed.module]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    let candidate = &program.theories["candidate"];
    for (def, expected) in [
        ("inherited", BTreeSet::from(["knob".to_owned()])),
        ("cancelled", BTreeSet::new()),
        ("length", BTreeSet::new()),
        ("restricted", BTreeSet::from(["knob".to_owned()])),
        ("foreign", BTreeSet::new()),
    ] {
        assert_eq!(
            effective_parameters(
                &program,
                &candidate.name,
                &candidate.defs[def].body,
                std::iter::empty(),
                &BTreeMap::new(),
                &BTreeMap::new()
            ),
            Some(expected),
            "{def}"
        );
    }
}

// The parser caps nesting at 64 and tree height at 192, and evaluation stops at 128 nested
// expansions. Exercise inputs near those limits on half the default test-thread stack.
#[test]
fn expressions_at_the_nesting_limits_evaluate_on_a_small_stack() {
    let lets: String = (1..56)
        .map(|k| format!("let y{k} = y{} + x in ", k - 1))
        .collect();
    let constant_lets: String = (1..56)
        .map(|k| format!("let y{k} = y{} + 1 in ", k - 1))
        .collect();
    let parens = (0..30).fold("x".to_string(), |e, _| format!("(1 + {e})"));
    let [sum, longest_sum] = [120, 190].map(|n| vec!["1"; n].join(" + "));
    let mut source = String::new();
    for method in ["interval_enclosure", "exact_symbolic", "exact_rational"] {
        writeln!(
            source,
            "claim constant_lets_{method} : (let y0 = 1 in {constant_lets}y55) == 56 by {method}
claim sum_{method} : {sum} == 120 by {method}
claim longest_sum_{method} : {longest_sum} == 190 by {method}"
        )
        .unwrap();
    }
    for method in ["interval_enclosure", "exact_symbolic"] {
        writeln!(
            source,
            "claim lets_{method} : forall x in [0, 1], (let y0 = x in {lets}y55) >= 0 by {method}
claim parens_{method} : forall x in [0, 1], {parens} >= 30 by {method}"
        )
        .unwrap();
    }
    let residual = ["z"; 110].join(" + ");
    writeln!(
        source,
        "claim deep_root : certified_root(z in range(1, 2), {residual} - 110) == 1 by interval_enclosure"
    )
    .unwrap();
    let sum = ["t"; 90].join(" + ");
    writeln!(
        source,
        "claim deep_ode : ode t in [0, 1] {{ y' = {sum} - 90 * t from 0 approx 0 }}
  residual <= 0.000001, error <= 1 by ode_residual"
    )
    .unwrap();
    let results = std::thread::Builder::new()
        .stack_size(1 << 20)
        .spawn(move || findings(&source))
        .unwrap()
        .join()
        .unwrap();
    assert_eq!(results.len(), 15);
    assert_eq!(
        results["deep_ode"]
            .measures
            .get("cells")
            .and_then(|v| v.as_str()),
        Some("1"),
        "{:?}",
        results["deep_ode"]
    );
    assert_eq!(results["deep_ode"].measures["residual.y.hi"], "0");
    for (name, finding) in &results {
        if name.starts_with("longest_sum") {
            assert_unresolved(finding, UnresolvedReason::WorkLimit);
        } else {
            assert_class(finding, "conditional_result");
        }
    }
}

#[test]
fn conjunction_claims_certify_conflict_and_refuse_in_interval_and_rational_checkers() {
    let source = r#"
table samples(a, b)
  | r1 => 1, 2
  | r2 => 2, 3

def pos(x) when x > 0 = x

claim iv_pass : 3 < pi and pi < 4 by interval_enclosure
claim iv_nested : 1 < 2 and 2 < 3 and 3 < 4 by interval_enclosure
claim iv_quantified : forall x in [0, 1], 0 <= x and x <= 1 by interval_enclosure
claim iv_conflict_first : 4 < pi and pi < 4 by interval_enclosure
claim iv_conflict_second : 3 < pi and pi < 3 by interval_enclosure
claim iv_conflict_over_loose : exp(1) * exp(-1) == 1 and 4 < 3 by interval_enclosure
claim iv_loose : 3 < pi and exp(1) * exp(-1) == 1 by interval_enclosure
claim iv_refusal_guard : 3 < pi and pos(-1) > 0 by interval_enclosure
claim iv_refusal_domain : forall x in [2, 1], 0 <= x and x <= 1 by interval_enclosure

claim rat_folds_pass : sum(r in samples, r["a"]) == 3 and prod(r in samples, r["b"]) == 6 by exact_rational
claim rat_nested : 1 + 1 == 2 and 2 * 3 == 6 and 5 - 2 == 3 by exact_rational
claim rat_conflict_second : sum(r in samples, r["a"]) == 3 and prod(r in samples, r["b"]) == 7 by exact_rational
claim rat_conflict_over_irrational : exp(1) > 0 and 1 == 2 by exact_rational
claim rat_unresolved : sum(r in samples, r["a"]) == 3 and exp(1) > 0 by exact_rational
claim rat_refusal_guard : sum(r in samples, r["a"]) == 3 and pos(-1) == 0 by exact_rational
"#;
    let results = findings(source);

    for name in [
        "iv_pass",
        "iv_nested",
        "iv_quantified",
        "rat_folds_pass",
        "rat_nested",
    ] {
        assert_class(&results[name], "conditional_result");
    }
    for name in [
        "iv_conflict_first",
        "iv_conflict_second",
        "iv_conflict_over_loose",
    ] {
        assert_conflict(&results[name], ENCLOSURE);
    }
    for name in ["rat_conflict_second", "rat_conflict_over_irrational"] {
        assert_conflict(&results[name], EXACT);
    }
    assert_unresolved(&results["iv_loose"], UnresolvedReason::BoundTooLoose);
    assert_unresolved(
        &results["rat_unresolved"],
        UnresolvedReason::OptimizerInconclusive,
    );
    for name in ["iv_refusal_guard", "iv_refusal_domain", "rat_refusal_guard"] {
        assert_class(&results[name], "blocked");
        assert!(
            matches!(
                results[name].disposition,
                Disposition::Blocked {
                    reason: RefusalReason::DomainViolation,
                    ..
                }
            ),
            "{name}: {:?}",
            results[name]
        );
    }
}
