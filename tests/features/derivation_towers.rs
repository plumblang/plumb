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
  by interval_enclosure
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
    assert!(ids(&report, "open_premises").is_empty());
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
            ("energy_positive", "interval_enclosure"),
            ("energy_sum", "exact_rational")
        ]
    );

    let out = cli(dir.path(), &["check", "audit.plumb", "--out", "run"]);
    assert!(out.status.success(), "{out:?}");
    let receipt: Value =
        serde_json::from_slice(&fs::read(dir.path().join("run/receipt.json")).unwrap()).unwrap();
    assert_eq!(receipt["body"]["axiom_summary"]["counts"]["discharged"], 2);
    assert_eq!(
        receipt["body"]["axiom_summary"]["open_premise_ids"],
        serde_json::json!([])
    );

    // The upstream module alone has not seen the proofs.
    let alone = tower(&[("action.plumb", ACTION)]);
    let out = cli(alone.path(), &["check", "action.plumb"]);
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn a_failed_downstream_proof_leaves_the_premise_an_open_premise() {
    let wrong = |text: &str| text.replace("energy(2) == 8", "energy(2) == 9");
    let dir = tower(&[
        ("action.plumb", &wrong(ACTION)),
        ("background.plumb", &wrong(BACKGROUND)),
        ("audit.plumb", &AUDIT.replace("  expect compared\n", "")),
    ]);
    let report = axioms(dir.path(), "audit.plumb");
    assert_eq!(ids(&report, "discharged"), ["math.energy_positive"]);
    assert_eq!(ids(&report, "open_premises"), ["numeric.energy_sum"]);
}

const RESTATING: &str = r#"import action (toy.signal, math.energy_positive, numeric.energy_sum)
def energy(x): Dimensionless = x - 5
claim energy_positive discharges math.energy_positive
  by interval_enclosure
claim energy_sum discharges numeric.energy_sum
  by exact_rational
theory model {
  a : Dimensionless
  predict toy.signal = energy(a) assuming math.energy_positive, numeric.energy_sum
}
"#;

#[test]
fn a_claim_without_a_proposition_proves_what_its_premise_states() {
    // The proposition keeps the meaning it has in the premise's module: `energy` there is
    // `action.energy`, not the background's own `energy`, which would fail both proofs.
    let dir = tower(&[
        ("action.plumb", ACTION),
        ("background.plumb", RESTATING),
        ("audit.plumb", &AUDIT.replace("  expect compared\n", "")),
    ]);
    let report = axioms(dir.path(), "audit.plumb");
    assert_eq!(
        ids(&report, "discharged"),
        ["math.energy_positive", "numeric.energy_sum"]
    );
    let restated = RESTATING.replace(
        "claim energy_positive discharges",
        "claim energy_positive : forall x in [0, 10], energy(x) > 0\n  discharges",
    );
    let dir = tower(&[
        ("action.plumb", ACTION),
        ("background.plumb", &restated),
        ("audit.plumb", AUDIT),
    ]);
    refused(dir.path(), "audit.plumb", "P0207", "same proposition");

    let wrong = ACTION.replace("energy(2) == 8", "energy(2) == 9");
    let dir = tower(&[
        ("action.plumb", &wrong),
        ("background.plumb", RESTATING),
        ("audit.plumb", &AUDIT.replace("  expect compared\n", "")),
    ]);
    let report = axioms(dir.path(), "audit.plumb");
    assert_eq!(ids(&report, "discharged"), ["math.energy_positive"]);
    assert_eq!(ids(&report, "open_premises"), ["numeric.energy_sum"]);

    let unstated = ACTION.replace("  states energy(0) + energy(1) + energy(2) == 8\n", "");
    let dir = tower(&[
        ("action.plumb", &unstated),
        ("background.plumb", RESTATING),
        ("audit.plumb", AUDIT),
    ]);
    refused(dir.path(), "audit.plumb", "P0207", "states no proposition");
}

#[test]
fn only_provable_premise_kinds_state_a_proposition() {
    let dir = tower(&[("action.plumb", ACTION)]);
    assert!(cli(dir.path(), &["check", "action.plumb"]).status.success());
    for (kind, help) in [
        ("PhysicalOntology", "test this premise against data"),
        (
            "CalibrationAndInstrument",
            "describe this premise with a string literal",
        ),
        (
            "StatisticalModel",
            "describe this premise with a string literal",
        ),
    ] {
        let action = ACTION.replace(
            "math.energy_positive : MathematicalPremise",
            &format!("math.energy_positive : {kind}"),
        );
        let dir = tower(&[("action.plumb", &action)]);
        refused(
            dir.path(),
            "action.plumb",
            "P0207",
            &format!("help: remove `states` and {help}"),
        );
    }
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
            "only `MathematicalPremise` and `NumericalApproximation` premises",
        ),
        (
            "numeric.energy_sum : NumericalApproximation \"Three-term sum of the energy agrees with its closed form.\"\n  states energy(0) + energy(1) + energy(2) == 8\n",
            "numeric.energy_sum : RegimeApproximation \"Three-term sum of the energy agrees with its closed form.\"\n",
            "P0207",
            "help: restate the approximation as a `MathematicalPremise` or `NumericalApproximation`",
        ),
        (
            "numeric.energy_sum : NumericalApproximation \"Three-term sum of the energy agrees with its closed form.\"\n  states energy(0) + energy(1) + energy(2) == 8\n",
            "numeric.energy_sum : PhysicalOntology \"Three-term sum of the energy agrees with its closed form.\"\n",
            "P0207",
            "help: test this premise against data instead of discharging it with a claim",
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
        "  states energy(0) + energy(1) + energy(2) == 8\nclaim local_sum : energy(0) + energy(1) + energy(2) == 8 discharges numeric.energy_sum by exact_rational\n",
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

#[test]
fn a_workspace_module_under_a_std_directory_cannot_discharge_a_standard_library_premise() {
    let dir = tempdir().unwrap();
    let nested = dir.path().join("proj/std");
    fs::create_dir_all(&nested).unwrap();
    fs::write(
        nested.join("main.plumb"),
        "import std.astroparticle.cosmic_electrons.dampe_shape\nclaim mine : 1 == 1\n  discharges math.monotone_scaled_power_law\n  by exact_rational\n",
    )
    .unwrap();
    let lock = cli(dir.path(), &["lock", "."]);
    assert!(lock.status.success(), "{lock:?}");
    let out = cli(dir.path(), &["validate", "."]);
    assert!(!out.status.success(), "{out:?}");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("P0207") && stderr.contains("only the standard library can discharge it"),
        "{stderr}"
    );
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
    audit_tower_with(CANDIDATE_ACTION, proposal)
}

fn audit_tower_with(action: &str, proposal: &str) -> plumb::check::Report {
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
                SourceFile::with_id(FileId(2), "action.plumb", action),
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

    // A premise stated lower in the candidate's tower is still a candidate premise.
    let unmarked = audit_tower_with(
        &CANDIDATE_ACTION.replace("math.cand.", "math."),
        &PROPOSAL.replace("math.cand.", "math."),
    );
    assert!(
        unmarked
            .diagnostics
            .iter()
            .any(|d| d.code.as_str() == "P0343"),
        "{:#?}",
        unmarked.diagnostics
    );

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

#[test]
fn an_unproved_candidate_premise_suggests_checkers_but_a_referee_premise_does_not() {
    let unproved = PROPOSAL
        .replace(
            "claim coupling_positive : forall x in [0, 2], coupling(x) > 0\n  discharges math.cand.coupling_positive\n  by certified_quadrature\n",
            "",
        )
        .replace(
            "assuming regime.compression, math.cand.coupling_positive",
            "assuming regime.compression, math.cand.coupling_positive, math.referee_bound",
        );
    let report = audit_tower(&unproved);
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    let suggested = |id: &str| {
        let goal = report
            .open_goals
            .iter()
            .find(|g| g.kind == plumb::domain::GoalKind::UnprovedAssumption && g.target() == id)
            .unwrap_or_else(|| panic!("{id}: {:#?}", report.open_goals));
        !goal.resolution_paths.is_empty()
    };
    assert!(suggested("math.cand.coupling_positive"));
    assert!(!suggested("math.referee_bound"));
}

const LADDER: &str = r#"
role probe.ratio
assumption regime.compression : RegimeApproximation
assumption regime.template : RegimeApproximation
inference summary : probe.ratio = 2 +- 1 {
  conditioned on compressed requires regime.compression, regime.template
}
inference middle : probe.ratio = 2 +- 1 {
  conditioned on reduced requires regime.compression
  supersedes summary when not regime.compression
}
measurement raw : probe.ratio = RAW +- 1 {
  supersedes middle when not regime.compression
}
theory proposal { x in [1, 3] predict probe.ratio = x }
compare summary_fit : summary ~ proposal accept chi2 <= 4 by consistency_graph
compare raw_fit : raw ~ proposal accept chi2 <= 4 by consistency_graph
"#;

fn check_ladder(source: &str) -> plumb::check::Report {
    plumb::check::check_with_modules(
        &[plumb::syntax::span::SourceFile::new("ladder.plumb", source)],
        &std::collections::BTreeMap::new(),
        &plumb::check::MemoryStore::default(),
    )
}

fn broken_premise(report: &plumb::check::Report) -> &plumb::domain::OpenGoal {
    let goals: Vec<_> = report
        .open_goals
        .iter()
        .filter(|g| g.kind == plumb::domain::GoalKind::BrokenPremise)
        .collect();
    assert_eq!(goals.len(), 1, "{:#?}", report.open_goals);
    goals[0]
}

#[test]
fn a_revoked_premise_is_promoted_through_every_tier_to_the_raw_floor() {
    let report = check_ladder(&LADDER.replace("RAW", "2"));
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    let goal = broken_premise(&report);
    assert_eq!(goal.observation.as_deref(), Some("summary"));
    assert_eq!(goal.promotion_targets, ["raw"]);
    assert!(
        goal.summary
            .contains("promotion chain summary -> middle -> raw"),
        "{goal:#?}"
    );
    assert!(
        goal.resolution_paths
            .iter()
            .any(|path| path.text()
                == "test against `raw` instead of `summary` (via `supersedes`)"),
        "{goal:#?}"
    );
    assert_eq!(
        report.findings["raw_fit"].disposition.class_key(),
        "compared"
    );

    let far = check_ladder(&LADDER.replace("RAW", "20"));
    assert_eq!(far.findings["raw_fit"].disposition.class_key(), "conflict");
    assert_eq!(broken_premise(&far).promotion_targets, ["raw"]);
}

#[test]
fn every_missing_premise_is_promoted_not_only_the_first() {
    // `regime.template` comes first and no tier routes around it.
    let report = check_ladder(&LADDER.replace("RAW", "2").replace(
        "requires regime.compression, regime.template",
        "requires regime.template, regime.compression",
    ));
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    let goal = broken_premise(&report);
    assert_eq!(
        goal.missing_premises,
        ["regime.compression", "regime.template"]
    );
    assert_eq!(goal.promotion_targets, ["raw"]);
    assert!(
        goal.summary
            .contains("promotion chain summary -> middle -> raw"),
        "{goal:#?}"
    );
}

#[test]
fn an_ambiguous_promotion_stops_and_a_cyclic_ladder_is_refused() {
    let ambiguous = LADDER.replace("RAW", "2").replace(
        "theory proposal",
        "measurement raw_b : probe.ratio = 2 +- 1 {\n  supersedes middle when not regime.compression\n}\ntheory proposal",
    );
    let report = check_ladder(&ambiguous);
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    let goal = broken_premise(&report);
    assert_eq!(goal.promotion_targets, ["middle"]);
    assert!(
        goal.summary
            .contains("ambiguous promotion from `middle` to `raw`, `raw_b`"),
        "{goal:#?}"
    );

    let cyclic = LADDER.replace("RAW", "2").replace(
        "  supersedes middle when not regime.compression\n",
        "  supersedes middle when not regime.compression\n  conditioned on raw_premise requires regime.compression\n",
    ).replace(
        "inference summary : probe.ratio = 2 +- 1 {\n",
        "inference summary : probe.ratio = 2 +- 1 {\n  supersedes raw when not regime.compression\n",
    );
    let report = check_ladder(&cyclic);
    assert!(
        report.diagnostics.iter().any(|d| d.code.as_str() == "P0330"
            && d.message
                .contains("supersession of `raw` -> supersession of `summary`")),
        "{:#?}",
        report.diagnostics
    );
}

#[test]
fn observations_a_budget_runs_together_are_one_promotion_hop() {
    let joint = LADDER.replace("RAW", "2").replace(
        "theory proposal",
        "measurement raw_b : probe.ratio = 2 +- 1 {\n  supersedes middle when not regime.compression\n}\nscope together {\n  check middle_block: middle accept chi2 <= 4 when raw, raw_b accept chi2 <= 8\n}\ntheory proposal",
    );
    let report = check_ladder(&joint);
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    let goal = broken_premise(&report);
    assert_eq!(goal.promotion_targets, ["raw", "raw_b"]);
    assert!(
        goal.summary
            .contains("promotion chain summary -> middle -> raw + raw_b")
            && !goal.summary.contains("ambiguous"),
        "{goal:#?}"
    );
    assert_eq!(
        goal.next_step().as_deref(),
        Some("test against `raw` and `raw_b` together instead of `summary` (via `supersedes`)")
    );
}

const TIERED_REFEREE: &str = r#"
role probe.ratio
assumption regime.compression : RegimeApproximation
assumption regime.template : RegimeApproximation
inference summary : probe.ratio = 2 +- 1 {
  conditioned on compressed requires regime.compression, regime.template
}
inference middle : probe.ratio = 2 +- 1 {
  conditioned on reduced requires regime.template
  supersedes summary when not regime.compression
}
measurement raw : probe.ratio = RAW +- 1 {
  supersedes middle when not regime.template
}
scope frozen {
  check ratio_block: summary accept chi2 <= 4
}
"#;

fn audit_ladder(raw: &str, candidate: &str) -> plumb::check::Report {
    audit_ladder_with(raw, "", candidate)
}

fn audit_ladder_with(raw: &str, policy: &str, candidate: &str) -> plumb::check::Report {
    use plumb::syntax::span::{FileId, SourceFile};
    plumb::check::audit_with_modules(
        &[SourceFile::new("proposal.plumb", candidate)],
        &std::collections::BTreeMap::from([(
            "referee".into(),
            SourceFile::with_id(
                FileId(1),
                "referee.plumb",
                TIERED_REFEREE
                    .replace("RAW", raw)
                    .replace("scope frozen {\n", &format!("scope frozen {{\n{policy}")),
            ),
        )]),
        &plumb::check::MemoryStore::default(),
        "proposal",
        "frozen",
        None,
    )
}

#[test]
fn an_audit_routes_each_revoked_premise_down_to_the_raw_floor() {
    let candidate = "import referee\ntheory proposal { x in [1, 3] predict probe.ratio = x }\n";
    let report = audit_ladder("2", candidate);
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    let block = &report.findings["frozen::ratio_block"];
    assert_eq!(block.observed[0].name, "raw");
    let route = &block.measures["supersession"];
    assert!(
        route.contains("summary -> middle when not regime.compression")
            && route.contains("middle -> raw when not regime.template"),
        "{route}"
    );
    assert_eq!(
        report.audit_summary.as_ref().unwrap().status,
        plumb::domain::AuditStatus::Consistent
    );

    let far = audit_ladder("20", candidate);
    assert_eq!(
        far.audit_summary.as_ref().unwrap().status,
        plumb::domain::AuditStatus::Contradicted
    );

    // A candidate's own grant carries authority only where the scope allows it.
    let granting = candidate.replace(
        "predict probe.ratio = x",
        "assume regime.template\n  predict probe.ratio = x",
    );
    let unallowed = audit_ladder("2", &granting);
    assert_eq!(
        unallowed.findings["frozen::ratio_block"].observed[0].name,
        "raw"
    );
    let allowed = audit_ladder_with("2", "  allow regime.template\n", &granting);
    let block = &allowed.findings["frozen::ratio_block"];
    assert_eq!(block.observed[0].name, "middle", "{block:#?}");
    assert_eq!(
        allowed.audit_summary.as_ref().unwrap().status,
        plumb::domain::AuditStatus::Consistent
    );
}

fn axis_manifest(id: &str) -> String {
    format!(
        r#"{{"schema_version":"plumb.axis_manifest/v1","id":"manifest","items":[{{"id":"{id}","role":"phot.magnitude","unit":"mag","coordinate":""}}]}}"#
    )
}

const UPSTREAM_FIT: &str = r#"role phot.magnitude: mag
artifact prior_rows: Axes from "prior.json"
artifact params: Axes from "params.json"
artifact prior_design: CSV layout matrix from "prior.csv" axes params, prior_rows
measurement prior: phot.magnitude {value 0 mag noise gaussian(sigma = 1 mag)}
fit source: prior ~ linear(prior_design)
  valid p in [-1 mag, 5 mag]
  emit (p: phot.magnitude = q["p"])
  by validated_gls
"#;

const DOWNSTREAM_FIT: &str = r#"import upstream
artifact later_rows: Axes from "later.json"
artifact later_design: CSV layout matrix from "later.csv" axes params, later_rows
measurement later: phot.magnitude {value LATER mag noise gaussian(sigma = 1 mag)}
fit stacked: later ~ linear(later_design)
  pin p from source.p
  emit (p: phot.magnitude = q["p"])
  accept chi2 <= 4
  by validated_gls
"#;

#[test]
fn a_downstream_fit_pins_a_factor_emitted_upstream() {
    let check = |main: String| {
        let dir = tower(&[
            ("upstream.plumb", UPSTREAM_FIT),
            ("main.plumb", &main),
            ("prior.json", &axis_manifest("prior")),
            ("later.json", &axis_manifest("later")),
            ("params.json", &axis_manifest("p")),
            ("prior.csv", "1\n"),
            ("later.csv", "1\n"),
        ]);
        let out = cli(dir.path(), &["check", "main.plumb"]);
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let later = |value: &str| DOWNSTREAM_FIT.replace("LATER", value);
    assert!(check(later("2")).contains("COMPARED(chi2_min=2)"));
    assert!(check(later("4")).contains("CONFLICT(CertifiedEnclosure): chi2_min = 8"));
    // The downstream range must lie inside the range the upstream fit certified.
    let wider = check(later("2").replace("  emit", "  valid p in [-1 mag, 7 mag]\n  emit"));
    assert!(
        wider.contains("BLOCKED(DomainViolation)")
            && wider.contains("must lie within the validity domain of `source.p`"),
        "{wider}"
    );
}

const THERMAL_REFEREE: &str = r#"role probe.temperature: K
role probe.ratio
assumption regime.blackbody: RegimeApproximation "The source radiates as a blackbody."
inference ratio_summary: probe.ratio = SUMMARY +- 1 {
  conditioned on thermal requires regime.blackbody
}
scope frozen {
  check ratio_block: ratio_summary accept chi2 <= 4
}
"#;

const THERMAL_BRIDGE: &str = r#"import referee
rule ratio_from_temperature: (probe.temperature) -> probe.ratio
  grants regime.blackbody
  = temperature / 1 K
"#;

#[test]
fn a_rule_in_one_module_grants_the_premise_a_downstream_comparison_needs() {
    let check = |summary: &str, bridge: &str| {
        let dir = tower(&[
            (
                "referee.plumb",
                &THERMAL_REFEREE.replace("SUMMARY", summary),
            ),
            ("bridge.plumb", bridge),
            (
                "main.plumb",
                "import bridge\ntheory hot { t: K in [1 K, 3 K] predict probe.temperature = t }\ncompare fits: ratio_summary ~ hot accept chi2 <= 4 by consistency_graph\n",
            ),
        ]);
        let out = cli(dir.path(), &["check", "main.plumb"]);
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    assert!(check("2", THERMAL_BRIDGE).contains("COMPARED(chi2=0"));
    assert!(check("20", THERMAL_BRIDGE).contains("CONFLICT(CertifiedEnclosure)"));
    let ungranted = check(
        "2",
        &THERMAL_BRIDGE.replace("  grants regime.blackbody\n", ""),
    );
    assert!(
        ungranted.contains("BLOCKED(IncompatibleConditioning)"),
        "{ungranted}"
    );
}

#[test]
fn a_candidate_cannot_supply_its_own_bridge_or_fit_under_audit() {
    use plumb::syntax::span::{FileId, SourceFile};
    let audit = |candidate: &str| {
        plumb::check::audit_with_modules(
            &[SourceFile::new(
                "proposal.plumb",
                "import referee\nimport bridge\ntheory hot { t: K in [1 K, 3 K] predict probe.temperature = t }\n",
            )],
            &std::collections::BTreeMap::from([
                (
                    "referee".into(),
                    SourceFile::with_id(
                        FileId(1),
                        "referee.plumb",
                        THERMAL_REFEREE.replace("SUMMARY", "2"),
                    ),
                ),
                (
                    "bridge".into(),
                    SourceFile::with_id(FileId(2), "bridge.plumb", candidate),
                ),
            ]),
            &plumb::check::MemoryStore::default(),
            "proposal",
            "frozen",
            None,
        )
    };
    let forbidden = |report: &plumb::check::Report, name: &str| {
        assert!(
            report.diagnostics.iter().any(|d| d.code.as_str() == "P0342"
                && d.message
                    .contains(&format!("candidate declaration `{name}` is forbidden"))),
            "{:#?}",
            report.diagnostics
        );
    };
    forbidden(&audit(THERMAL_BRIDGE), "ratio_from_temperature");
    forbidden(
        &audit(
            "import referee\nfit stacked: ratio_summary ~ linear(design) as q\n  emit (r: probe.ratio = q[\"r\"])\n  by validated_gls\n",
        ),
        "stacked",
    );

    // Nor can a rule in the candidate's own file grant a standard-library premise.
    let dir = tower(&[(
        "main.plumb",
        "import std.cosmology.time_delays\nrule lens_from_h0: (cosmo.hubble_constant) -> lens.b1608_time_delay_distance\n  grants regime.b1608_lens_profile\n  = c / hubble_constant\ntheory t { h in [60 km/s/Mpc, 80 km/s/Mpc] predict cosmo.hubble_constant = h }\naudit t against std.cosmology.time_delays\n",
    )]);
    refused(
        dir.path(),
        "main.plumb",
        "P0342",
        "candidate declaration `lens_from_h0` is forbidden",
    );
}

#[test]
fn the_standard_gauss_legendre_rule_certifies_its_moments_and_a_perturbed_node_does_not() {
    let rule = plumb::stdlib::EMBEDDED_STD
        .iter()
        .find(|(name, ..)| *name == "std.math.quadrature")
        .map(|(_, _, text)| *text)
        .unwrap();
    let check = |text: &str| {
        let report = check_ladder(text);
        assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
        report.findings["gauss_legendre_8_moments"]
            .disposition
            .class_key()
    };
    assert_eq!(check(rule), "conditional_result");
    let perturbed = rule.replacen(
        "0.183434642495649804939476142360, 0.362683783378361982965150449277",
        "0.183434642495649904939476142360, 0.362683783378361982965150449277",
        1,
    );
    assert_ne!(perturbed, rule);
    assert_eq!(check(&perturbed), "conflict");
}

#[test]
fn a_broken_premise_goal_lists_every_conditioned_stage_and_ancestor() {
    let report = check_ladder(
        r#"
role probe.ratio
assumption regime.compression : RegimeApproximation
assumption regime.template : RegimeApproximation
assumption regime.source : RegimeApproximation
inference base : probe.ratio = 2 +- 1 {
  conditioned on sourced requires regime.source
}
inference summary : probe.ratio = 2 +- 1 {
  derived from base
  conditioned on compressed requires regime.compression
  conditioned on templated requires regime.template
}
theory proposal { x in [1, 3] predict probe.ratio = x }
compare summary_fit : summary ~ proposal accept chi2 <= 4 by consistency_graph
"#,
    );
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    let missing: Vec<_> = report
        .open_goals
        .iter()
        .filter(|g| g.kind == plumb::domain::GoalKind::BrokenPremise)
        .map(|g| (g.observation.as_deref(), g.missing_premises.join(", ")))
        .collect();
    assert_eq!(
        missing,
        [
            (Some("base"), "regime.source".to_owned()),
            (
                Some("summary"),
                "regime.compression, regime.template".to_owned()
            ),
        ]
    );
    let finding = &report.findings["summary_fit"];
    assert!(
        format!("{:?}", finding.disposition).contains("requiring `regime.compression`"),
        "{finding:?}"
    );
}
