use super::cli;
use plumb::check::{MemoryStore, Report, check};
use plumb::syntax::diag::{Code, HoleInfo};
use plumb::syntax::parser::{dump_expr, format, parse, parse_expr};
use plumb::syntax::span::SourceFile;
use serde_json::{Value, json};
use std::fs;

const FLIGHT: &str = "\
role demo.distance: km
measurement seen: demo.distance = 5 +- 1 km
theory Flight {
  param duration : s
  param v : m/s
  predict demo.distance = ((?)) * duration
}
compare test : seen ~ Flight at duration = 1 s, v = 5 km/s accept chi2 <= 4 by gaussian_ldlt
";

fn run(text: &str) -> Report {
    check(
        &[SourceFile::new("draft.plumb", text)],
        &MemoryStore::default(),
    )
}

fn holes(text: &str) -> Vec<HoleInfo> {
    let report = run(text);
    assert!(report.findings.is_empty() && report.expectations.is_empty());
    assert!(report.audit_summary.is_none() && report.open_goals.is_empty());
    assert_eq!(report.axiom_summary, Default::default());
    assert!(report.ir_sha256.is_empty() && report.scope_id.is_none());
    assert!(report.emitted.is_empty());
    assert_eq!(
        report.diagnostics.len(),
        text.matches('?').count(),
        "{:?}",
        report.diagnostics
    );
    report
        .diagnostics
        .into_iter()
        .zip(text.match_indices('?'))
        .map(|(d, (i, _))| {
            assert_eq!(d.code, Code::UnfilledHole, "{d:?}");
            assert_eq!(d.primary.span.start as usize, i);
            assert_eq!(d.primary.span.end as usize, i + 1);
            assert!(d.fix.is_none());
            *d.hole.unwrap()
        })
        .collect()
}

#[test]
fn prediction_refuses_before_scoring_then_passes_or_conflicts_when_filled() {
    let h = &holes(FLIGHT)[0];
    assert_eq!(h.expected_unit.as_deref(), Some("m/s"));
    assert_eq!(h.role.as_deref(), Some("demo.distance"));
    assert_eq!(
        h.signature.as_deref(),
        Some("predict Flight.demo.distance : km")
    );
    assert_eq!(h.candidates, ["v"]);
    for (fill, result) in [("v", "compared"), ("0 m/s", "conflict")] {
        let report = run(&FLIGHT.replace('?', fill));
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        assert_eq!(report.findings["test"].disposition.class_key(), result);
    }
    let report = run(&FLIGHT.replace('?', "duration"));
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == Code::DimensionMismatch)
    );
}

#[test]
fn contextual_units_nested_arithmetic_calls_guards_and_unknowns() {
    let hs = holes(
        "\
def speed(x : km, t : s, y : cm) : m/s = (? + x) / ?
def foo(b : m, time: s) : m = b
def bar(x : m) = foo(time = ?, b = ?)
def radius : m = sqrt(?)
def guard : m = if ? then ? else 2 m
def length = ?^2 == 1 m^2
def product(x : m) : m = ? * ?
def unknown(x : s) = ?
claim test : forall n in [1, 2], (?) + n == 1 by exact_rational
",
    );
    let types: Vec<_> = hs.iter().map(|h| h.expected_type.as_deref()).collect();
    assert_eq!(
        types,
        [
            Some("m"),
            Some("s"),
            Some("s"),
            Some("m"),
            Some("m^2"),
            Some("Predicate"),
            Some("m"),
            Some("m"),
            None,
            None,
            None,
            Some("Dimensionless")
        ]
    );
    assert_eq!(hs[0].candidates, ["x", "y"]);
    assert_eq!(hs[1].candidates, ["t"]);
    assert_eq!(hs[3].candidates, ["x"]);
    assert_eq!(hs[5].expected_unit, None);
    assert_eq!(hs[11].candidates, ["n"]);
    for h in &hs[8..=10] {
        assert!(h.expected_unit.is_none() && h.candidates.is_empty());
    }
}

#[test]
fn unused_and_unreachable_holes_never_admit_or_discharge_evidence() {
    for draft in [
        "def unused : m = ?",
        "def ignored = let unneeded = ? in 1",
        "def dead = if 1 == 1 then 1 else ?",
        "def erased = 0 * ?",
        "assumption math.sum : MathematicalPremise \"One and one make two.\"\n  states 1 + ? == 2\nclaim proof : 1 + 1 == 2\n  discharges math.sum\n  by exact_rational",
        "theory T { param x in [0, 1] where ? }",
    ] {
        holes(&format!(
            "{draft}\nclaim ready : 1 == 1 by exact_rational\n"
        ));
    }
}

#[test]
fn parsed_holes_survive_formatting_and_remain_distinct_from_recovery() {
    let (expr, diags) = parse_expr(&SourceFile::new("draft", "((?))"));
    assert!(diags.is_empty());
    assert_eq!(dump_expr(&expr), "(hole)");
    let file = SourceFile::new("draft.plumb", "-- why?\ndef trial(t:s):m= ((?))*t\n");
    let parsed = parse(&file);
    assert!(parsed.diagnostics.is_empty());
    assert_eq!(parsed.module.holes.len(), 1);
    let pretty = format(&parsed.module, &file);
    let next = SourceFile::new("draft.plumb", &pretty);
    let parsed = parse(&next);
    assert!(parsed.diagnostics.is_empty());
    assert_eq!(parsed.module.holes.len(), 1);
    assert_eq!(format(&parsed.module, &next), pretty);
    assert_eq!(run(&pretty).diagnostics[0].code, Code::UnfilledHole);
}

#[test]
fn cli_reports_token_location_and_writes_diagnostics_without_a_receipt() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    fs::write(root.join("draft.plumb"), FLIGHT.replace('\n', "\r\n")).unwrap();
    let out = cli(
        root,
        &["--json", "check", "draft.plumb", "--out", "attempt"],
    );
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    let result: Value = serde_json::from_slice(&out.stdout).unwrap();
    let d = &result["diagnostics"][0];
    assert_eq!(d["code"], "P0304");
    assert_eq!(d["file"], "draft.plumb");
    assert_eq!(d["line"], 6);
    assert_eq!(
        d["column"],
        FLIGHT.lines().nth(5).unwrap().find('?').unwrap() + 1
    );
    assert_eq!(d["hole"], json!(holes(FLIGHT)[0]));
    assert!(result.get("findings").is_none());
    let saved: Value =
        serde_json::from_slice(&fs::read(root.join("attempt/diagnostics.json")).unwrap()).unwrap();
    assert_eq!(saved["diagnostics"], result["diagnostics"]);
    for name in ["receipt.json", "report.md"] {
        assert!(!root.join("attempt").join(name).exists());
    }
    let repeat = || {
        cli(
            root,
            &[
                "--json",
                "check",
                "draft.plumb",
                "--out",
                "attempt",
                "--force",
            ],
        )
    };
    fs::write(root.join("draft.plumb"), FLIGHT.replace('?', "v")).unwrap();
    assert!(repeat().status.success());
    let attempt = root.join("attempt");
    assert!(attempt.join("receipt.json").is_file() && attempt.join("report.md").is_file());
    assert!(!attempt.join("diagnostics.json").exists());
    fs::write(attempt.join("notes.txt"), "keep").unwrap();
    fs::write(root.join("draft.plumb"), FLIGHT).unwrap();
    assert_eq!(repeat().status.code(), Some(2));
    assert!(attempt.join("diagnostics.json").is_file());
    assert!(!attempt.join("receipt.json").exists() && !attempt.join("report.md").exists());
    assert_eq!(
        fs::read_to_string(attempt.join("notes.txt")).unwrap(),
        "keep"
    );
}

#[test]
fn lexical_types_keep_shadowing_inheritance_and_coordinate_uncertainty_separate() {
    let hs = holes(
        "\
role test.height: km
theory Trial {
  param h : km
  param dt : s
  def speed : m/s = 1 m/s
  def current(t : s) : m = speed * t
  predict test.height(z) = let offset = 1 m in offset + ((?)) * dt
}
theory Child extends Trial { param child : m/s }
def times(x: m, g: Function[m, s]) : s = g(?)
def apply(g: Function[s, m], t: s) : m = g(t)
def use(f: Function[s, km], t: s) : m = apply(?, t)
def shadow(a: km, b : s) = let a = 1 m in a + ?
def rate(t : s) : m = deriv(t, ?)
def integral_check : m = integral(t in range(0 s, 2 s), ?)
def impossible(x : m) : m = ? + 1 s
claim truth : ? by exact_rational
",
    );
    let prediction = &hs[0];
    assert_eq!(
        prediction.signature.as_deref(),
        Some("predict Trial.test.height(z) : km")
    );
    assert_eq!(prediction.candidates, ["speed"]);
    assert_eq!(
        json!(prediction.locals),
        json!([
            {"name":"current","type":"Function[s, m]"},
            {"name":"dt","type":"s"},
            {"name":"h","type":"km"},
            {"name":"offset","type":"m"},
            {"name":"speed","type":"m/s"},
            {"name":"z","type":null},
        ])
    );
    assert_eq!(hs[1].candidates, ["x"]);
    assert_eq!(hs[2].expected_type.as_deref(), Some("Function[s, m]"));
    assert!(hs[2].expected_unit.is_none());
    assert_eq!(hs[2].candidates, ["f"]);
    assert_eq!(hs[3].locals[0].ty.as_deref(), Some("m"));
    assert_eq!(hs[4].expected_unit.as_deref(), Some("m*s"));
    assert_eq!(hs[5].expected_unit.as_deref(), Some("m/s"));
    assert!(hs[6].expected_unit.is_none() && hs[6].candidates.is_empty());
    assert_eq!(hs[7].expected_type.as_deref(), Some("Predicate"));
}

const CASSINI: &str = "\
theory light_time {
  param offset in [-1, 1]
  predict gravity.ppn_gamma_minus_one = 0 assuming regime.ppn_metric
}
audit light_time against std.gravity.cassini
";

#[test]
fn warm_audit_does_not_replay_a_score_for_a_hole_or_an_unselected_draft() {
    let dir = tempfile::tempdir().unwrap();
    let root = dir.path();
    let path = root.join("draft.plumb");
    let audit = |args: &[&str], code| {
        let out = cli(
            root,
            &[&["--json", "audit", "draft.plumb"][..], args].concat(),
        );
        assert_eq!(out.status.code(), Some(code), "{out:?}");
        serde_json::from_slice::<Value>(&out.stdout).unwrap()
    };
    fs::write(&path, CASSINI).unwrap();
    let result = audit(&[], 0);
    assert!(result["audit_summary"].is_object());
    assert_eq!(result, audit(&[], 0));
    fs::write(&path, CASSINI.replace("0 assuming", "? assuming")).unwrap();
    let draft = audit(&[], 2);
    assert!(draft.get("findings").is_none() && draft.get("audit_summary").is_none());
    let d = &draft["diagnostics"][0];
    assert_eq!(d["code"], "P0304");
    assert_eq!(d["hole"]["role"], "gravity.ppn_gamma_minus_one");
    assert_eq!(d["hole"]["candidates"], json!(["offset"]));
    assert_eq!(audit(&["--no-cache"], 2), draft);
    let named = CASSINI.replace("audit light_time against std.gravity.cassini",
        "audit chosen: light_time against std.gravity.cassini { fix offset = 0 }\naudit unused: light_time against std.gravity.cassini { fix offset = ? }");
    fs::write(&path, named).unwrap();
    let err = audit(&["--case", "chosen"], 2);
    assert_eq!(err["diagnostics"][0]["code"], "P0304");
    assert_eq!(
        err["diagnostics"][0]["hole"]["expected_unit"],
        "Dimensionless"
    );
    assert_eq!(err["diagnostics"][0]["line"], 6);
    fs::write(&path, CASSINI).unwrap();
    assert_eq!(result, audit(&[], 0));
    fs::write(root.join("point.json"), r#"{"offset":"0 + ((?))"}"#).unwrap();
    for key in ["fix", "witness"] {
        let err = audit(&[&format!("--{key}"), "point.json"], 2);
        let d = &err["diagnostics"][0];
        assert_eq!(d["code"], "P0304");
        assert_eq!(d["file"], format!("{key}.offset"));
        assert_eq!(d["line"], 1);
        assert_eq!(d["column"], 7);
        assert!(err.get("audit_summary").is_none());
    }
}

#[test]
fn let_expectations_follow_lexical_reads_and_reject_contradictory_units() {
    let hs = holes(
        "\
def travel(t:s, v:m/s) : m = let speed = ? in speed * t
def delay(t:s) : s = let y = ? in let z = y in z
def shadow(t:s) : s = let y = ? in let y = 1 s in y
def inconsistent = let y = ? in (y == 1 m) and (y == 1 s)
def bad = 1 m == ? == 1 s
def dist(t:s) : m = let x = ? in let y = t in x * y
claim sum: forall t in [?, 1 s], ? == t by exact_rational
",
    );
    let units: Vec<_> = hs.iter().map(|h| h.expected_unit.as_deref()).collect();
    assert_eq!(
        units,
        [
            Some("m/s"),
            Some("s"),
            None,
            None,
            None,
            Some("m/s"),
            Some("s"),
            Some("s")
        ]
    );
    assert_eq!(hs[0].candidates, ["v"]);
    assert_eq!(hs[1].candidates, ["t"]);
    assert!(hs[6].locals.is_empty());
    assert_eq!(hs[7].candidates, ["t"]);
}

#[test]
fn holes_in_observations_bounds_and_premises_keep_their_own_context() {
    let hs = holes(
        "\
role test.length : m
measurement obs : test.length { value ? noise gaussian(sigma = ?) }
theory stationary { param t : s in [?, 1] predict test.length = ? }
compare test : obs ~ stationary at t = ? accept ? by gaussian_ldlt
assumption math.a : MathematicalPremise \"An example.\"
  states 1 + ? == 2
convention my_unit : m = ? \"a\"
",
    );
    for h in &hs[..2] {
        assert_eq!(h.expected_unit.as_deref(), Some("m"));
        assert_eq!(h.role.as_deref(), Some("test.length"));
    }
    assert_eq!(hs[2].expected_unit.as_deref(), Some("s"));
    assert_eq!(hs[2].signature.as_deref(), Some("stationary.t : s"));
    assert_eq!(hs[3].role.as_deref(), Some("test.length"));
    assert_eq!(hs[4].expected_unit.as_deref(), Some("s"));
    assert_eq!(hs[5].expected_type.as_deref(), Some("Predicate"));
    assert_eq!(hs[6].signature.as_deref(), Some("assumption math.a states"));
    assert_eq!(hs[7].signature.as_deref(), Some("convention my_unit : m"));
}

#[test]
fn rule_inputs_and_uninstantiated_mixins_use_only_declared_context() {
    let hs = holes(
        "\
role test.speed: m/s
role test.duration: s
role test.length: m
rule move : (test.speed, test.duration) -> test.length = ? * duration
mixin base {
  param v : m/s
  param t : s
  def f(x:s) : m = x * ?
  predict test.length = ? * t
}
",
    );
    for h in &hs {
        assert_eq!(h.expected_unit.as_deref(), Some("m/s"));
    }
    assert_eq!(hs[0].candidates, ["test.speed"]);
    assert_eq!(hs[1].candidates, ["v"]);
    assert_eq!(hs[2].candidates, ["v"]);
    assert_eq!(hs[2].role.as_deref(), Some("test.length"));
}
