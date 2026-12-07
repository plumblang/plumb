use plumb::domain::assumption::{AxiomBucket, AxiomReport, DischargedBy};
use plumb::domain::{Assumption, AssumptionKind, AssumptionLedger};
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
  discharged by sum_is_two

claim sum_is_two : 1 + 1 == 2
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
                AxiomBucket::CalibrationFloor
            }
            AssumptionKind::RegimeApproximation
            | AssumptionKind::NumericalApproximation
            | AssumptionKind::MathematicalPremise => AxiomBucket::BurnDownTargets,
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
        &report.calibration_floor,
        &report.burn_down_targets,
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
            c.calibration_floor,
            c.burn_down_targets,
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
            assert_eq!(report.burn_down_targets.len(), 1);
        }
        let report = axiom_report(order, Some(&proved));
        assert_eq!(report.counts.discharged, 1);
        assert!(report.burn_down_targets.is_empty());
    }
}

#[test]
fn proved_premises_are_discharged_and_numerical_bounds_stay_burn_down_targets() {
    let report = axioms(MODULE, &[]);
    assert_eq!(ids(&report, "discharged"), ["math.sum"]);
    assert_eq!(ids(&report, "postulates"), ["ontology.steady"]);
    assert_eq!(
        ids(&report, "calibration_floor"),
        ["stat.gaussian_readings"]
    );
    assert_eq!(ids(&report, "burn_down_targets"), ["numeric.series_cutoff"]);
    let proof = &report["discharged"][0]["discharged_by"];
    assert_eq!(proof["claim"], "sum_is_two");
    assert_eq!(proof["checker"], "exact_rational");
    assert_eq!(
        report["burn_down_targets"][0]["kind"],
        "numerical_approximation"
    );
    assert_eq!(
        report["counts"],
        serde_json::json!({"discharged": 1, "postulates": 1, "calibration_floor": 1, "burn_down_targets": 1, "tested_domain": 0})
    );

    let claim = axioms(MODULE, &["--claim", "sum_is_two"]);
    assert_eq!(claim["counts"]["discharged"], 0);
    assert!(ids(&claim, "burn_down_targets").is_empty());
}

#[test]
fn a_refuted_discharging_claim_leaves_its_premise_a_burn_down_target() {
    let source = MODULE
        .replace("states 1 + 1 == 2", "states 1 + 1 == 3")
        .replace(
            "claim sum_is_two : 1 + 1 == 2",
            "claim sum_is_two : 1 + 1 == 3",
        );
    let report = axioms(&source, &[]);
    assert!(ids(&report, "discharged").is_empty());
    assert_eq!(
        ids(&report, "burn_down_targets"),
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
    assert_eq!(ids(&report, "burn_down_targets"), ["regime.ppn_metric"]);
    assert_eq!(ids(&report, "calibration_floor"), ["stat.ppn_marginal"]);
}

#[test]
fn receipts_and_reports_carry_the_burn_down_summary() {
    let dir = tempdir().unwrap();
    fs::write(dir.path().join("main.plumb"), MODULE).unwrap();
    let out = cli(dir.path(), &["check", "main.plumb", "--out", "run"]);
    assert!(out.status.success(), "{out:?}");
    let receipt: Value =
        serde_json::from_slice(&fs::read(dir.path().join("run/receipt.json")).unwrap()).unwrap();
    assert_eq!(
        receipt["body"]["axiom_summary"],
        serde_json::json!({
            "discharged": 1,
            "postulates": 1,
            "calibration_floor": 1,
            "burn_down_targets": ["numeric.series_cutoff"],
            "tested_domain": 0
        })
    );
    let report = fs::read_to_string(dir.path().join("run/report.md")).unwrap();
    assert!(
        report.contains(
            "- Assumptions: 1 discharged, 1 postulates, 1 calibration floor, 1 burn-down targets, 0 tested domain"
        ),
        "{report}"
    );
    let text = cli(dir.path(), &["axioms", "main.plumb"]);
    let text = String::from_utf8(text.stdout).unwrap();
    for line in [
        "discharged=1  postulates=1  calibration_floor=1  burn_down_targets=1  tested_domain=0",
        "Burn-Down Targets (1)",
        "[NumericalApproximation] numeric.series_cutoff",
        "by sum_is_two (exact_rational)",
    ] {
        assert!(text.contains(line), "{text}");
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
fn parameter_boxes_are_the_tested_domain_not_burn_down_targets() {
    // The explicit `at` box and the theory's default box for the unbound `y` are the ranges the
    // verdict is quantified over, so only the declared regime stays a burn-down target.
    let report = axioms(BOXED, &[]);
    assert_eq!(
        ids(&report, "tested_domain"),
        ["boxed_fits::box.x", "boxed_fits::box.y"]
    );
    assert_eq!(ids(&report, "burn_down_targets"), ["regime.linear"]);
    for (i, statement) in ["x in [1, 3]", "y in [-1, 1]"].into_iter().enumerate() {
        let premise = &report["tested_domain"][i];
        assert_eq!(premise["kind"], "parameter_domain");
        assert_eq!(premise["statement"], statement);
    }
    assert_eq!(report["counts"]["tested_domain"], 2);
    assert_eq!(report["counts"]["burn_down_targets"], 1);

    let dir = tempdir().unwrap();
    fs::write(dir.path().join("main.plumb"), BOXED).unwrap();
    let out = cli(dir.path(), &["check", "main.plumb", "--out", "run"]);
    assert!(out.status.success(), "{out:?}");
    let receipt: Value =
        serde_json::from_slice(&fs::read(dir.path().join("run/receipt.json")).unwrap()).unwrap();
    assert_eq!(receipt["body"]["axiom_summary"]["tested_domain"], 2);
    assert_eq!(
        receipt["body"]["axiom_summary"]["burn_down_targets"],
        serde_json::json!(["regime.linear"])
    );
    let markdown = fs::read_to_string(dir.path().join("run/report.md")).unwrap();
    assert!(
        markdown.contains(
            "- Assumptions: 0 discharged, 0 postulates, 1 calibration floor, 1 burn-down targets, 2 tested domain\n"
        ),
        "{markdown}"
    );
    let text = String::from_utf8(cli(dir.path(), &["axioms", "main.plumb"]).stdout).unwrap();
    for line in [
        "Tested Domain (2)",
        "[ParameterDomain] boxed_fits::box.x  (boxed_fits) — x in [1, 3]",
        "[ParameterDomain] boxed_fits::box.y  (boxed) — y in [-1, 1]",
    ] {
        assert!(text.contains(line), "{text}");
    }
}

#[test]
fn the_parameter_domain_kind_cannot_be_declared() {
    let dir = tempdir().unwrap();
    for source in [
        "assumption box.x : ParameterDomain \"x lies in [0, 1].\"\n",
        "assumptions ParameterDomain {\n  box.x \"x lies in [0, 1].\"\n}\n",
    ] {
        fs::write(dir.path().join("main.plumb"), source).unwrap();
        let out = cli(dir.path(), &["check", "main.plumb"]);
        assert_eq!(out.status.code(), Some(2), "{source} {out:?}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains(
                "`ParameterDomain` is reserved for the parameter boxes a `compare` searches"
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
    for (args, text) in [
        (
            &["axioms", "main.plumb", "--claim", "nope"][..],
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
    let out = cli(
        dir.path(),
        &["--json", "axioms", "main.plumb", "--claim", "nope"],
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
        "claim sum_is_two : 1 + 1 == 2\n  by exact_rational\n\nassumption math.sum : MathematicalPremise \"One and one make two.\"\n  states 1 + 1 == 2\n  discharged by sum_is_two\n",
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
