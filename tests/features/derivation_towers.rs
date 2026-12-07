use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};
use tempfile::tempdir;

const ACTION: &str = r#"role toy.signal : Dimensionless
def energy(x): Dimensionless = x^2 + 1
assumption math.energy_positive : MathematicalPremise "The energy density stays positive."
  states forall x in [0, 10], energy(x) > 0
assumption numeric.energy_sum : NumericalApproximation "Three-term sum of the energy agrees with its closed form."
  states energy(0) + energy(1) + energy(2) == 8
"#;

const BACKGROUND: &str = r#"import action
claim energy_positive : forall x in [0, 10], energy(x) > 0
  discharges math.energy_positive
  by certified_quadrature
claim energy_sum : energy(0) + energy(1) + energy(2) == 8
  discharges numeric.energy_sum
  by exact_rational
theory model {
  a : Dimensionless
  predict toy.signal = energy(a) assuming math.energy_positive, numeric.energy_sum
}
"#;

const AUDIT: &str = r#"import background
measurement reading : toy.signal = 2 +- 1
compare model_fits : reading ~ model
  at a = 1
  accept chi2 <= 4
  expect compared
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

fn tower(files: &[(&str, &str)]) -> tempfile::TempDir {
    let dir = tempdir().unwrap();
    for (name, text) in files {
        fs::write(dir.path().join(name), text).unwrap();
    }
    dir
}

fn axioms(dir: &Path, entry: &str) -> Value {
    let out = cli(dir, &["--json", "axioms", entry]);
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

fn refused(dir: &Path, entry: &str, code: &str, text: &str) {
    let out = cli(dir, &["check", entry]);
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(code) && stderr.contains(text),
        "{code} {text}: {stderr}"
    );
}

#[test]
fn a_downstream_claim_discharges_a_premise_declared_upstream() {
    let dir = tower(&[
        ("action.plumb", ACTION),
        ("background.plumb", BACKGROUND),
        ("audit.plumb", AUDIT),
    ]);
    let report = axioms(dir.path(), "audit.plumb");
    assert_eq!(
        ids(&report, "discharged"),
        ["math.energy_positive", "numeric.energy_sum"]
    );
    assert!(ids(&report, "burn_down_targets").is_empty());
    let proofs: Vec<_> = report["discharged"]
        .as_array()
        .unwrap()
        .iter()
        .map(|a| {
            (
                a["discharged_by"]["claim"].as_str().unwrap(),
                a["discharged_by"]["checker"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        proofs,
        [
            ("energy_positive", "certified_quadrature"),
            ("energy_sum", "exact_rational")
        ]
    );

    let out = cli(dir.path(), &["check", "audit.plumb", "--out", "run"]);
    assert!(out.status.success(), "{out:?}");
    let receipt: Value =
        serde_json::from_slice(&fs::read(dir.path().join("run/receipt.json")).unwrap()).unwrap();
    assert_eq!(receipt["body"]["axiom_summary"]["discharged"], 2);
    assert_eq!(
        receipt["body"]["axiom_summary"]["burn_down_targets"],
        serde_json::json!([])
    );

    // The upstream module alone has not seen the proofs.
    let alone = tower(&[("action.plumb", ACTION)]);
    let out = cli(alone.path(), &["check", "action.plumb"]);
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn a_failed_downstream_proof_leaves_the_premise_a_burn_down_target() {
    let wrong = |text: &str| text.replace("energy(2) == 8", "energy(2) == 9");
    let dir = tower(&[
        ("action.plumb", &wrong(ACTION)),
        ("background.plumb", &wrong(BACKGROUND)),
        ("audit.plumb", &AUDIT.replace("  expect compared\n", "")),
    ]);
    let report = axioms(dir.path(), "audit.plumb");
    assert_eq!(ids(&report, "discharged"), ["math.energy_positive"]);
    assert_eq!(ids(&report, "burn_down_targets"), ["numeric.energy_sum"]);
}

#[test]
fn discharges_must_name_one_stated_premise_of_the_same_proposition() {
    for (from, to, code, text) in [
        (
            "  states energy(0) + energy(1) + energy(2) == 8\n",
            "",
            "P0207",
            "states no proposition",
        ),
        (
            "states forall x in [0, 10], energy(x) > 0",
            "states forall x in [0, 9], energy(x) > 0",
            "P0207",
            "same proposition",
        ),
        (
            "math.energy_positive : MathematicalPremise",
            "math.energy_positive : RegimeApproximation",
            "P0207",
            "MathematicalPremise or NumericalApproximation",
        ),
    ] {
        let dir = tower(&[
            ("action.plumb", &ACTION.replace(from, to)),
            ("background.plumb", BACKGROUND),
            ("audit.plumb", AUDIT),
        ]);
        refused(dir.path(), "audit.plumb", code, text);
    }

    let twice = format!(
        "{BACKGROUND}claim again : energy(0) + energy(1) + energy(2) == 8\n  discharges numeric.energy_sum\n  by exact_rational\n"
    );
    let dir = tower(&[
        ("action.plumb", ACTION),
        ("background.plumb", &twice),
        ("audit.plumb", AUDIT),
    ]);
    refused(dir.path(), "audit.plumb", "P0121", "already discharged by");

    let declared = ACTION.replace(
        "  states energy(0) + energy(1) + energy(2) == 8\n",
        "  states energy(0) + energy(1) + energy(2) == 8\n  discharged by local_sum\nclaim local_sum : energy(0) + energy(1) + energy(2) == 8 by exact_rational\n",
    );
    let dir = tower(&[
        ("action.plumb", &declared),
        ("background.plumb", BACKGROUND),
        ("audit.plumb", AUDIT),
    ]);
    refused(dir.path(), "audit.plumb", "P0121", "already discharged by");
}

#[test]
fn a_workspace_claim_cannot_discharge_a_standard_library_premise() {
    let dir = tower(&[(
        "main.plumb",
        "import std.astroparticle.cosmic_electrons.dampe_shape\nclaim mine : 1 == 1\n  discharges math.monotone_scaled_power_law\n  by exact_rational\n",
    )]);
    refused(dir.path(), "main.plumb", "P0207", "standard library");
}

const REFEREE: &str = r#"
role probe.summary
assumption regime.compression : RegimeApproximation
assumption math.referee_bound : MathematicalPremise "The referee's bound holds."
  states 2 > 1
inference summary : probe.summary = 1 +- 1 {
  conditioned on compression requires regime.compression
}
scope frozen {
  allow regime.compression
  check summary_fits: summary accept chi2 <= 4
}
"#;

const CANDIDATE_ACTION: &str = r#"
def coupling(x) = x^2 + 1
assumption math.cand.coupling_positive : MathematicalPremise "The coupling stays positive."
  states forall x in [0, 2], coupling(x) > 0
"#;

fn audit_tower(proposal: &str) -> plumb::check::Report {
    use plumb::syntax::span::{FileId, SourceFile};
    plumb::check::audit_with_modules(
        &[SourceFile::new("proposal.plumb", proposal)],
        &std::collections::BTreeMap::from([
            (
                "referee".into(),
                SourceFile::with_id(FileId(1), "referee.plumb", REFEREE),
            ),
            (
                "action".into(),
                SourceFile::with_id(FileId(2), "action.plumb", CANDIDATE_ACTION),
            ),
        ]),
        &plumb::check::MemoryStore::default(),
        "proposal",
        "frozen",
        None,
    )
}

const PROPOSAL: &str = r#"
import referee
import action
claim coupling_positive : forall x in [0, 2], coupling(x) > 0
  discharges math.cand.coupling_positive
  by certified_quadrature
theory proposal {
  a in [0, 2]
  predict probe.summary = coupling(a) / coupling(a)
    assuming regime.compression, math.cand.coupling_positive
}
"#;

#[test]
fn a_candidate_proof_discharges_its_own_premise_without_granting_authority() {
    let report = audit_tower(PROPOSAL);
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    let block = &report.findings["frozen::summary_fits"];
    assert_eq!(block.disposition.class_key(), "compared", "{block:#?}");
    let proof = block.assumptions.assumptions["math.cand.coupling_positive"]
        .discharged_by
        .as_ref()
        .expect("discharged");
    assert_eq!(proof.claim, "coupling_positive");
    assert_eq!(proof.checker, "certified_quadrature");

    // A candidate proof never stands in for a referee premise.
    let stolen = PROPOSAL.replace(
        "discharges math.cand.coupling_positive",
        "discharges math.referee_bound",
    );
    let report = audit_tower(&stolen.replace("forall x in [0, 2], coupling(x) > 0\n", "2 > 1\n"));
    assert!(
        report.diagnostics.iter().any(|d| d.code.as_str() == "P0342"
            && d.message
                .contains("cannot discharge referee premise `math.referee_bound`")),
        "{:#?}",
        report.diagnostics
    );
}
