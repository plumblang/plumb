use plumb::domain::{
    Assumption, AssumptionKind, AssumptionLedger, AxiomBucket, AxiomReport, DischargedBy,
};
use plumb::evaluate::ledger::axiom_report;
use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use tempfile::tempdir;

const MODULE: &str = r#"assumption ontology.steady : PhysicalOntology "The signal does not vary."
assumption stat.gaussian_readings : StatisticalModel "Gaussian reading errors."
assumption numeric.series_cutoff : NumericalApproximation "Three series terms suffice."
assumption math.sum : MathematicalPremise "One and one make two."
  states 1 + 1 == 2

claim sum_is_two : 1 + 1 == 2
  discharges math.sum
  by exact_rational

role demo.signal : Dimensionless
measurement reading : demo.signal = 2 +- 1 {
  assuming stat.gaussian_readings
}
theory steady {
  x : Dimensionless
  predict demo.signal = x assuming ontology.steady, numeric.series_cutoff, math.sum
}
compare steady_fits : reading ~ steady
  at x = 2
  accept chi2 <= 4
  by gaussian_ldlt
"#;

fn cli(dir: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(dir)
        .env("PLUMB_CACHE_DIR", dir.join(".test-cache"))
        .args(args)
        .output()
        .unwrap()
}

fn axioms(source: &str, args: &[&str]) -> Value {
    let dir = tempdir().unwrap();
    fs::write(dir.path().join("main.plumb"), source).unwrap();
    let mut full = vec!["--json", "axioms", "main.plumb"];
    full.extend(args);
    let out = cli(dir.path(), &full);
    assert!(out.status.success(), "{out:?}");
    serde_json::from_slice(&out.stdout).unwrap()
}

fn ids(report: &Value, bucket: &str) -> Vec<String> {
    report[bucket]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| a["id"].as_str().unwrap().to_owned())
        .collect()
}

fn assumption(id: &str, kind: AssumptionKind, discharged: bool) -> Assumption {
    Assumption {
        discharged_by: discharged.then(|| DischargedBy {
            claim: "proof".into(),
            checker: "exact_rational".into(),
            theorem: None,
            axioms: Vec::new(),
        }),
        id: id.into(),
        kind,
        statement: String::new(),
        introduced_by: None,
    }
}

#[test]
fn every_assumption_kind_lands_in_exactly_one_bucket() {
    let schema: Value =
        serde_json::from_str(include_str!("../../schemas/v1/receipt.schema.json")).unwrap();
    let kinds: Vec<AssumptionKind> =
        serde_json::from_value(schema["$defs"]["assumption"]["properties"]["kind"]["enum"].clone())
            .unwrap();
    assert_eq!(kinds.len(), 7);
    let mut ledger = AssumptionLedger::default();
    for (i, &kind) in kinds.iter().enumerate() {
        let expected = match kind {
            AssumptionKind::PhysicalOntology => AxiomBucket::Postulates,
            AssumptionKind::CalibrationAndInstrument | AssumptionKind::StatisticalModel => {
                AxiomBucket::EmpiricalFloor
            }
            AssumptionKind::RegimeApproximation
            | AssumptionKind::NumericalApproximation
            | AssumptionKind::MathematicalPremise => AxiomBucket::OpenPremises,
            AssumptionKind::ParameterDomain => AxiomBucket::TestedDomain,
        };
        let open = assumption(&format!("open.{i}"), kind, false);
        let proved = assumption(&format!("proved.{i}"), kind, true);
        assert_eq!(AxiomBucket::of(&open), expected, "{kind:?}");
        assert_eq!(
            AxiomBucket::of(&proved),
            AxiomBucket::Discharged,
            "{kind:?}"
        );
        ledger.insert(open);
        ledger.insert(proved);
    }
    let report = AxiomReport::from_ledger(&ledger);
    let mut seen: Vec<&str> = [
        &report.discharged,
        &report.postulates,
        &report.empirical_floor,
        &report.open_premises,
        &report.tested_domain,
    ]
    .into_iter()
    .flatten()
    .map(|a| a.id.as_str())
    .collect();
    seen.sort_unstable();
    let all: Vec<&str> = ledger.assumptions.keys().map(String::as_str).collect();
    assert_eq!(seen, all);
    let c = report.counts;
    assert_eq!(
        (
            c.discharged,
            c.postulates,
            c.empirical_floor,
            c.open_premises,
            c.tested_domain
        ),
        (7, 1, 2, 3, 1)
    );
}

#[test]
fn a_discharge_recorded_by_any_finding_counts_once() {
    let mut proved = AssumptionLedger::default();
    proved.insert(assumption(
        "math.p",
        AssumptionKind::MathematicalPremise,
        true,
    ));
    let mut blocked = AssumptionLedger::default();
    blocked.insert(assumption(
        "math.p",
        AssumptionKind::MathematicalPremise,
        false,
    ));
    blocked.insert(assumption(
        "regime.r",
        AssumptionKind::RegimeApproximation,
        false,
    ));
    for order in [[&blocked, &proved], [&proved, &blocked]] {
        for only in [None, Some(&blocked)] {
            let report = axiom_report(order, only);
            assert_eq!(report.counts.discharged, 1);
            assert_eq!(report.open_premises.len(), 1);
        }
        let report = axiom_report(order, Some(&proved));
        assert_eq!(report.counts.discharged, 1);
        assert!(report.open_premises.is_empty());
    }
}

#[test]
fn proved_premises_are_discharged_and_numerical_bounds_stay_open_premises() {
    let report = axioms(MODULE, &[]);
    assert_eq!(ids(&report, "discharged"), ["math.sum"]);
    assert_eq!(ids(&report, "postulates"), ["ontology.steady"]);
    assert_eq!(ids(&report, "empirical_floor"), ["stat.gaussian_readings"]);
    assert_eq!(ids(&report, "open_premises"), ["numeric.series_cutoff"]);
    let proof = &report["discharged"][0]["discharged_by"];
    assert_eq!(proof["claim"], "sum_is_two");
    assert_eq!(proof["checker"], "exact_rational");
    assert_eq!(
        report["open_premises"][0]["kind"],
        "numerical_approximation"
    );
    assert_eq!(
        report["counts"],
        serde_json::json!({"discharged": 1, "postulates": 1, "empirical_floor": 1, "open_premises": 1, "tested_domain": 0})
    );

    let claim = axioms(MODULE, &["--obligation", "sum_is_two"]);
    assert_eq!(claim["counts"]["discharged"], 0);
    assert!(ids(&claim, "open_premises").is_empty());
}

#[test]
fn a_refuted_discharging_claim_leaves_its_premise_an_open_premise() {
    let source = MODULE
        .replace("states 1 + 1 == 2", "states 1 + 1 == 3")
        .replace(
            "claim sum_is_two : 1 + 1 == 2",
            "claim sum_is_two : 1 + 1 == 3",
        );
    let report = axioms(&source, &[]);
    assert!(ids(&report, "discharged").is_empty());
    assert_eq!(
        ids(&report, "open_premises"),
        ["math.sum", "numeric.series_cutoff"]
    );
}

const CANDIDATE: &str = "theory starter {
  predict gravity.ppn_gamma_minus_one = 2.1e-5 assuming regime.ppn_metric
}
";

#[test]
fn audits_report_the_assumptions_of_the_referee_and_the_candidate() {
    let report = axioms(CANDIDATE, &["--scope", "std.gravity.cassini"]);
    assert_eq!(ids(&report, "open_premises"), ["regime.ppn_metric"]);
    assert_eq!(ids(&report, "empirical_floor"), ["stat.ppn_marginal"]);

    let dir = tempdir().unwrap();
    fs::write(dir.path().join("candidate.plumb"), CANDIDATE).unwrap();
    let audit = |args: &[&str]| {
        let out = cli(dir.path(), args);
        assert!(out.status.success(), "{out:?}");
        out
    };
    let scope = ["--scope", "std.gravity.cassini"];
    audit(&[&["audit", "candidate.plumb", "--out", "run"][..], &scope].concat());
    let receipt: Value =
        serde_json::from_slice(&fs::read(dir.path().join("run/receipt.json")).unwrap()).unwrap();
    assert_eq!(
        receipt["body"]["axiom_summary"]["open_premise_ids"],
        serde_json::json!(["regime.ppn_metric"])
    );
    let json = audit(&[&["--json", "audit", "candidate.plumb"][..], &scope].concat());
    let report: Value = serde_json::from_slice(&json.stdout).unwrap();
    assert_eq!(report["axiom_summary"], receipt["body"]["axiom_summary"]);
}

#[test]
fn receipts_and_reports_carry_the_axiom_summary() {
    let dir = tempdir().unwrap();
    fs::write(dir.path().join("main.plumb"), MODULE).unwrap();
    let out = cli(dir.path(), &["check", "main.plumb", "--out", "run"]);
    assert!(out.status.success(), "{out:?}");
    let receipt: Value =
        serde_json::from_slice(&fs::read(dir.path().join("run/receipt.json")).unwrap()).unwrap();
    assert_eq!(
        receipt["body"]["axiom_summary"],
        serde_json::json!({
            "counts": {
                "discharged": 1,
                "postulates": 1,
                "empirical_floor": 1,
                "open_premises": 1,
                "tested_domain": 0
            },
            "open_premise_ids": ["numeric.series_cutoff"]
        })
    );
    for _ in 0..2 {
        let json = cli(dir.path(), &["--json", "check", "main.plumb"]);
        let report: Value = serde_json::from_slice(&json.stdout).unwrap();
        assert_eq!(
            report["axiom_summary"], receipt["body"]["axiom_summary"],
            "{report}"
        );
    }
    let report = fs::read_to_string(dir.path().join("run/report.md")).unwrap();
    assert!(
        report.contains(
            "| `postulates` | 1 |\n| `empirical_floor` | 1 |\n| `open_premises` | 1 |\n| `tested_domain` | 0 |\n\nOpen premises: `numeric.series_cutoff`\n"
        ),
        "{report}"
    );
    let text = cli(dir.path(), &["axioms", "main.plumb"]);
    let text = String::from_utf8(text.stdout).unwrap();
    for line in [
        "plumb axioms main.plumb\nassumptions  discharged=1  postulates=1  empirical_floor=1  open_premises=1  tested_domain=0\n",
        "Open Premises (1)",
        "[NumericalApproximation] numeric.series_cutoff",
        "by sum_is_two (exact_rational)\n",
    ] {
        assert!(text.contains(line), "{text}");
    }
    let trace = cli(dir.path(), &["trace", "run/receipt.json"]);
    let trace = String::from_utf8(trace.stdout).unwrap();
    assert!(
        trace.contains("    discharged by sum_is_two (exact_rational)\n"),
        "{trace}"
    );
    assert!(!trace.contains("axioms: []"), "{trace}");
}

#[test]
fn an_assumption_without_a_statement_prints_no_dash() {
    let dir = tempdir().unwrap();
    let source = MODULE.replace(" \"Three series terms suffice.\"", "");
    fs::write(dir.path().join("main.plumb"), source).unwrap();
    let out = cli(dir.path(), &["check", "main.plumb", "--out", "run"]);
    assert!(out.status.success(), "{out:?}");
    for args in [
        &["trace", "run/receipt.json"][..],
        &["axioms", "main.plumb"],
    ] {
        let text = String::from_utf8(cli(dir.path(), args).stdout).unwrap();
        let line = text
            .lines()
            .find(|line| line.contains("numeric.series_cutoff  ("))
            .unwrap_or_else(|| panic!("{text}"));
        assert!(line.ends_with(')'), "{args:?} {text}");
    }
}

const BOXED: &str = r#"assumption stat.gaussian_readings : StatisticalModel "Gaussian reading errors."
assumption regime.linear : RegimeApproximation "The response is linear."

role demo.signal : Dimensionless
measurement reading : demo.signal = 2 +- 1 {
  assuming stat.gaussian_readings
}
theory boxed {
  x : Dimensionless in [0, 4]
  y : Dimensionless in [-1, 1]
  predict demo.signal = x + y assuming regime.linear
}
compare boxed_fits : reading ~ boxed
  at x in [1, 3]
  accept chi2 <= 4
  by consistency_graph
"#;

#[test]
fn parameter_boxes_are_the_tested_domain_not_open_premises() {
    // The explicit `at` box and the theory's default box for the unbound `y` are the ranges the
    // verdict is quantified over, so only the declared regime stays an open premise.
    let report = axioms(BOXED, &[]);
    assert_eq!(
        ids(&report, "tested_domain"),
        ["boxed_fits::box.x", "boxed_fits::box.y"]
    );
    assert_eq!(ids(&report, "open_premises"), ["regime.linear"]);
    for (i, statement) in ["x in [1, 3]", "y in [-1, 1]"].into_iter().enumerate() {
        let premise = &report["tested_domain"][i];
        assert_eq!(premise["kind"], "parameter_domain");
        assert_eq!(premise["statement"], statement);
    }
    assert_eq!(report["counts"]["tested_domain"], 2);
    assert_eq!(report["counts"]["open_premises"], 1);

    let dir = tempdir().unwrap();
    fs::write(dir.path().join("main.plumb"), BOXED).unwrap();
    let out = cli(dir.path(), &["check", "main.plumb", "--out", "run"]);
    assert!(out.status.success(), "{out:?}");
    let receipt: Value =
        serde_json::from_slice(&fs::read(dir.path().join("run/receipt.json")).unwrap()).unwrap();
    assert_eq!(
        receipt["body"]["axiom_summary"]["counts"]["tested_domain"],
        2
    );
    assert_eq!(
        receipt["body"]["axiom_summary"]["open_premise_ids"],
        serde_json::json!(["regime.linear"])
    );
    let markdown = fs::read_to_string(dir.path().join("run/report.md")).unwrap();
    assert!(
        markdown.contains(
            "| `discharged` | 0 |\n| `postulates` | 0 |\n| `empirical_floor` | 1 |\n| `open_premises` | 1 |\n| `tested_domain` | 2 |\n"
        ),
        "{markdown}"
    );
    let text = String::from_utf8(cli(dir.path(), &["axioms", "main.plumb"]).stdout).unwrap();
    for line in [
        "Tested Domain (2)",
        "\n  boxed_fits::box.x  (boxed_fits) — x in [1, 3]\n",
        "\n  boxed_fits::box.y  (boxed) — y in [-1, 1]\n",
    ] {
        assert!(text.contains(line), "{text}");
    }
    assert!(!text.contains("ParameterDomain"), "{text}");
    assert!(!text.contains("Discharged"), "{text}");
}

const CONSTRAINED: &str = r#"role demo.signal : Dimensionless
measurement reading : demo.signal = 2 +- 1
theory ranged {
  x : Dimensionless in [0, 4]
  where x > 1
  predict demo.signal = x
}
compare far : reading ~ ranged
  at x = 4
  accept chi2 <= 1
  by consistency_graph
"#;

#[test]
fn fixed_points_and_where_constraints_are_the_tested_domain() {
    let report = axioms(CONSTRAINED, &[]);
    assert_eq!(
        ids(&report, "tested_domain"),
        ["far::fixed.x", "ranged::where.1"]
    );
    assert!(ids(&report, "open_premises").is_empty(), "{report}");
    for premise in report["tested_domain"].as_array().unwrap() {
        assert_eq!(premise["kind"], "parameter_domain");
    }
    let goals = plumb::check::check(
        &[plumb::syntax::span::SourceFile::new(
            "main.plumb",
            CONSTRAINED,
        )],
        &plumb::check::MemoryStore::default(),
    )
    .open_goals;
    assert!(goals.is_empty(), "{goals:#?}");
}

#[test]
fn the_parameter_domain_kind_cannot_be_declared() {
    let dir = tempdir().unwrap();
    for source in [
        "assumption box.x : ParameterDomain \"x lies in [0, 1].\"\n",
        "assumptions ParameterDomain {\n  box.x \"x lies in [0, 1].\"\n}\n",
        "assumption box.x : ParameterDomain\n  states 1 == 1\n",
    ] {
        fs::write(dir.path().join("main.plumb"), source).unwrap();
        let out = cli(dir.path(), &["check", "main.plumb"]);
        assert_eq!(out.status.code(), Some(2), "{source} {out:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(
                "`ParameterDomain` is reserved for the parameter ranges a `compare` tests"
            ),
            "{source} {stderr}"
        );
        assert!(!stderr.contains("did you mean"), "{stderr}");
    }
}

#[test]
fn unknown_selections_and_malformed_modules_are_refused() {
    let dir = tempdir().unwrap();
    fs::write(dir.path().join("main.plumb"), MODULE).unwrap();
    fs::write(dir.path().join("broken.plumb"), "claim broken : 1 ==\n").unwrap();
    fs::write(dir.path().join("notes.txt"), MODULE).unwrap();
    fs::write(dir.path().join("candidate.plumb"), CANDIDATE).unwrap();
    fs::write(
        dir.path().join("empty.plumb"),
        "role demo.signal : Dimensionless\n",
    )
    .unwrap();
    for (args, text) in [
        (
            &["axioms", "empty.plumb", "--obligation", "nope"][..],
            "nothing named `nope` was checked; this file produced no findings.",
        ),
        (
            &["axioms", "main.plumb", "--locked"][..],
            "missing required workspace lockfile",
        ),
        (
            &["axioms", "main.plumb", "--obligation", "nope"][..],
            "nothing named `nope` was checked. Choose a claim, comparison or scope check: steady_fits, sum_is_two.",
        ),
        (
            &[
                "axioms",
                "candidate.plumb",
                "--theory",
                "nope",
                "--scope",
                "std.gravity.cassini",
            ],
            "unknown audit theory `nope`",
        ),
        (&["axioms", "broken.plumb"], "error[P0"),
        (&["axioms", "notes.txt"], "is not a `.plumb` module"),
    ] {
        let out = cli(dir.path(), args);
        assert_eq!(out.status.code(), Some(2), "{args:?} {out:?}");
        assert!(out.stdout.is_empty(), "{args:?} {out:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains(text), "{args:?} {stderr}");
    }
    fs::write(
        dir.path().join("unresolved.plumb"),
        "claim c : x == 1\n  by exact_rational\n",
    )
    .unwrap();
    for command in ["check", "axioms", "goals"] {
        for file in ["broken.plumb", "unresolved.plumb"] {
            let out = cli(dir.path(), &[command, file]);
            assert_eq!(out.status.code(), Some(2), "{command} {out:?}");
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(stderr.starts_with("error[P0"), "{command} {stderr}");
            assert_eq!(stderr.matches("error").count(), 1, "{command} {stderr}");
            let json = cli(dir.path(), &["--json", command, file]);
            let error: Value = serde_json::from_slice(&json.stdout).unwrap();
            assert!(
                error["message"].as_str().unwrap().starts_with("error[P0"),
                "{command} {error}"
            );
        }
    }
    let out = cli(
        dir.path(),
        &["--json", "axioms", "main.plumb", "--obligation", "nope"],
    );
    assert_eq!(out.status.code(), Some(2));
    let error: Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(error["status"], "error");
}

#[test]
fn axioms_no_cache_reads_and_writes_no_cached_module_results() {
    let dir = tempdir().unwrap();
    let cache = tempdir().unwrap();
    fs::write(
        dir.path().join("up.plumb"),
        "claim sum_is_two : 1 + 1 == 2\n  discharges math.sum\n  by exact_rational\n\nassumption math.sum : MathematicalPremise \"One and one make two.\"\n  states 1 + 1 == 2\n",
    )
    .unwrap();
    fs::write(
        dir.path().join("main.plumb"),
        "import up\n\nclaim three : 3 == 3\n  assuming math.sum\n  by exact_rational\n",
    )
    .unwrap();
    let run = |args: &[&str]| {
        let out = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(dir.path())
            .env("PLUMB_CACHE_DIR", cache.path().join("plumb"))
            .args(args)
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        out.stdout
    };
    run(&["lock"]);
    let modules = cache.path().join("plumb/modules");
    let artifacts = || fs::read_dir(&modules).map_or(0, |d| d.count());
    let uncached = run(&["--json", "axioms", "main.plumb", "--no-cache"]);
    assert_eq!(artifacts(), 0);
    let cached = run(&["--json", "axioms", "main.plumb"]);
    assert!(artifacts() > 0);
    assert_eq!(uncached, cached);
    let report: Value = serde_json::from_slice(&uncached).unwrap();
    assert_eq!(ids(&report, "discharged"), ["math.sum"]);
}
