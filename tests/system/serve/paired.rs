use super::{Session, cli};
use plumb::runner::lock_dir;
use serde_json::{Value, json};
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::tempdir;

const LAB: &str = r#"role initial: s
role echo: s
role reference: s
role carrier: Hz
bounded zero_point: abs(delta) <= 1 s
bounded other_error: abs(delta) <= 1 s
measurement timing: initial = 0 +- 1 s
scope bench { check known: timing accept chi2 <= 1 }
"#;

const MODELS: &str = r#"import lab
theory common {
  predict initial = 0 s
  predict echo = 0 s shared zero_point along 1
  predict reference = 0 s shared zero_point along 1
  predict carrier = 1 Hz
}
theory shifted extends common {
  override predict echo = 1 s shared zero_point along 1
}
"#;

const STUDY: &str = r#"study timing_test {
  datasets ["development", "repeat"]
  reviewed lab.timing
  identity lab.timing = ["development"]
  forecast echo - reference against bench {
    null common
    alternative shifted
    unit "s"
    sample "repeat23" uses ["repeat"]
    selection "Single paired observation fixed in advance."
    row "echo" weight 1
    row "reference" weight -1
    bias 0
    gaussian independent sigma 0.1 repeats 1
    size 0.005 power 0.90
  }
}
"#;
fn write(root: &Path, lab: &str, models: &str, study: &str) {
    for (name, content) in [("lab", lab), ("models", models), ("paired", study)] {
        fs::write(root.join(format!("{name}.plumb")), content).unwrap();
    }
    lock_dir(root).unwrap();
}

fn check(root: &Path, command: &[&str], extra: &[&str]) -> Value {
    cli(
        root,
        &root.join("cache"),
        &[command, extra, &["--offline", "--locked"]].concat(),
    )
}

const COVERAGE: &[&str] = &["coverage", "models.plumb", "--scope", "bench"];
const FORECAST: &[&str] = &["forecast", "models.plumb", "--study", "paired.plumb"];
const PAIR: &[&str] = &["--forecast", "echo", "--minus", "reference"];
const LABEL: &str = "lab::echo - lab::reference";

#[test]
fn find_a_control_without_naming_a_target_then_commit_and_score_the_suggested_experiment() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    // There is no study or outcome file to guide the search.
    fs::write(root.join("lab.plumb"), LAB).unwrap();
    fs::write(root.join("models.plumb"), MODELS).unwrap();
    lock_dir(root).unwrap();
    let report = check(
        root,
        COVERAGE,
        &["--suggest", "--size", "0.005", "--power", "0.9"],
    );
    let search = &report["suggestions"];
    assert_eq!(
        search["shortlist"],
        json!([{"role":LABEL,"additional_pairs":[["common","shifted"]]}]),
        "{report}"
    );
    assert_eq!(search["unseparated_pairs"], json!([]));
    assert_eq!(search["difference_search_limited"], false);
    for role in ["lab::echo", "lab::reference"] {
        assert_eq!(search["roles"][role]["comparisons"][0]["result"], "overlap");
    }
    let paired = &search["differences"][LABEL];
    assert_eq!(paired["components"], json!(["lab::echo", "lab::reference"]));
    assert_eq!(paired["next"], "design_paired_measurement");
    assert_eq!(paired["comparisons"][0]["result"], "separated");
    assert_eq!(paired["comparisons"][0]["gap_lower"], "1");
    assert!(paired["comparisons"][0]["sensitivity"]["sufficient_standard_error"].is_string());
    let named = check(root, COVERAGE, PAIR);
    assert_eq!(named["forecast"]["predictions"], paired["predictions"]);
    let mut session = Session::start(root, &root.join("cache"));
    let params = json!({"target":"models.plumb","scope":"bench","forecast":"echo","minus":"reference","offline":true,"locked":true});
    assert_eq!(session.call(1, "coverage", params.clone())["result"], named);
    let mut invalid = params;
    invalid.as_object_mut().unwrap().remove("forecast");
    assert_eq!(session.call(2, "coverage", invalid)["exit_code"], 2);
    session.finish();
    let target = paired["study_target"].as_str().unwrap();
    assert_eq!(target, "echo - reference");
    fs::write(
        root.join("paired.plumb"),
        STUDY.replace("echo - reference", &target.replace(" - ", "-")),
    )
    .unwrap();
    let formatted = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .args(["fmt", "paired.plumb"])
        .current_dir(root)
        .output()
        .unwrap();
    assert!(formatted.status.success(), "{formatted:?}");
    assert!(
        fs::read_to_string(root.join("paired.plumb"))
            .unwrap()
            .contains("forecast echo - reference against bench")
    );
    lock_dir(root).unwrap();
    let committed = check(root, FORECAST, &["--out", "frozen"]);
    assert_eq!(
        committed["coverage"]["forecast"]["predictions"], paired["predictions"],
        "{committed}"
    );
    let bias = &paired["predictions"]["common"]["biases"]["lab::zero_point"];
    assert_eq!(bias["component_loadings"], json!(["1", "1"]));
    assert_eq!(bias["coefficient"], "0");
    assert_eq!(committed["sample"]["status"], "no_declared_overlap");
    assert_eq!(committed["power"]["verdict"], "sufficient");
    assert_eq!(committed["power"]["test"]["reject_null_if"], "greater_than");
    assert_eq!(committed["design"]["forecast"]["minus"], "reference");
    let digest = committed["commitment_sha256"].as_str().unwrap();
    let replay = check(root, FORECAST, &["--verify", digest, "--no-cache"]);
    assert_eq!(replay["verified"], true);
    assert!(replay["score"].is_null());
    let outcomes =
        "release,row,repeat,unit,value\nrepeat23,reference,1,s,49.5\nrepeat23,echo,1,s,50.5\n";
    fs::write(root.join("fresh.csv"), outcomes).unwrap();
    let scored = check(
        root,
        FORECAST,
        &["--verify", digest, "--outcomes", "fresh.csv"],
    );
    assert_eq!(scored["score"]["statistic"], "1");
    assert_eq!(scored["score"]["decision"], "reject_null");
    assert_eq!(
        scored["score"]["within_prediction_region"],
        json!({"common":false,"shifted":true})
    );
    fs::write(
        root.join("fresh.csv"),
        outcomes.replace("reference", "unknown"),
    )
    .unwrap();
    assert_eq!(
        check(
            root,
            FORECAST,
            &["--verify", digest, "--outcomes", "fresh.csv"]
        )["exit_code"],
        2
    );
    fs::write(
        root.join("models.plumb"),
        MODELS.replace("reference = 0 s", "reference = 2 s"),
    )
    .unwrap();
    lock_dir(root).unwrap();
    let invalidated = check(
        root,
        FORECAST,
        &["--verify", digest, "--outcomes", "absent.csv"],
    );
    assert!(
        invalidated["message"]
            .as_str()
            .unwrap()
            .contains("commitment mismatch"),
        "{invalidated}"
    );
}

#[test]
fn equal_sizes_are_not_shared_errors_and_opposite_loadings_reinforce() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    for change in ["other_error along 1", "zero_point along -1"] {
        let models = MODELS.replace(
            "reference = 0 s shared zero_point along 1",
            &format!("reference = 0 s shared {change}"),
        );
        write(root, LAB, &models, STUDY);
        let suggestions = check(root, COVERAGE, &["--suggest"]);
        assert_eq!(suggestions["suggestions"]["shortlist"], json!([]));
        assert_eq!(suggestions["suggestions"]["differences"], json!({}));
        assert_eq!(
            suggestions["suggestions"]["unseparated_pairs"],
            json!([["common", "shifted"]])
        );
        let result = check(root, FORECAST, &[]);
        let forecast = &result["coverage"]["forecast"];
        assert_eq!(
            forecast["predictions"]["common"]["outer"],
            json!({"lo":"-2","hi":"2"})
        );
        assert_eq!(forecast["comparison"]["result"], "overlap");
        assert_eq!(result["power"]["verdict"], "indistinguishable_pair");
        assert!(result["power"]["test"].is_null());
    }
}

#[test]
fn reject_wrong_units_self_subtraction_and_mismatched_labels_or_weights() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(root, LAB, MODELS, STUDY);
    for (name, reason) in [
        ("carrier", "identical declared units"),
        ("lab::echo", "distinct roles"),
        ("absent", "unknown forecast role"),
    ] {
        let result = check(root, COVERAGE, &["--forecast", "echo", "--minus", name]);
        assert_eq!(result["forecast"]["comparison"]["result"], "unresolved");
        assert!(
            result["forecast"]["unavailable"]["common"]
                .as_str()
                .unwrap()
                .contains(reason)
        );
    }
    for source in [
        STUDY.replace("weight -1", "weight 1"),
        STUDY.replace("weight -1", "weight -2"),
        STUDY.replace("row \"reference\"", "row \"other\""),
        STUDY.replace("bias 0", "row \"bonus\" weight 0\n    bias 0"),
        STUDY.replace("echo - reference", "reference - echo"),
        STUDY.replace("echo - reference", "echo - echo"),
    ] {
        write(root, LAB, MODELS, &source);
        let result = check(root, FORECAST, &["--out", "saved"]);
        assert_eq!(result["exit_code"], 2, "{result}");
        assert!(!root.join("saved").exists());
    }
}
#[test]
fn a_control_must_use_the_same_parameter_assignment_and_only_cancels_its_loading() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let models = MODELS.replace(
        "reference = 0 s shared zero_point along 1",
        "reference = 0 s shared zero_point along 0.75",
    );
    write(root, LAB, &models, STUDY);
    let suggestions = check(root, COVERAGE, &["--suggest"]);
    let difference = &suggestions["suggestions"]["differences"][LABEL];
    assert_eq!(
        difference["predictions"]["common"]["biases"]["lab::zero_point"]["coefficient"],
        "1/4"
    );
    assert_eq!(difference["comparisons"][0]["gap_lower"], "1/2");
    let swapped = check(
        root,
        COVERAGE,
        &["--forecast", "reference", "--minus", "echo"],
    );
    assert_eq!(
        swapped["forecast"]["comparison"],
        json!({"result":"separated","higher":"common","gap_lower":"1/2"})
    );
    let uncertain = MODELS.replace(
        "  override predict echo = 1 s shared zero_point along 1",
        r#"  param offset in [0,2] s
  override predict echo = offset + 1 s shared zero_point along 1
  override predict reference = offset shared zero_point along 1"#,
    );
    write(root, LAB, &uncertain, STUDY);
    let result = check(root, COVERAGE, PAIR);
    let forecast = &result["forecast"];
    assert_eq!(
        forecast["predictions"]["shifted"]["nominal"],
        json!({"lo":"1","hi":"1"}),
        "{result}"
    );
    let points = forecast["predictions"]["shifted"]["points"]
        .as_array()
        .unwrap();
    assert!(points.len() > 1);
    assert!(points.iter().all(|p| p["value"] == "1"));
    assert_eq!(forecast["comparison"]["gap_lower"], "1");
    assert_eq!(
        forecast["predictions"]["shifted"]["affine"]["coefficients"]["offset"]["coefficient"],
        "0"
    );
    assert_eq!(
        check(root, COVERAGE, &["--suggest"])["suggestions"]["shortlist"][0]["role"],
        LABEL
    );
    // At 0, 1, 2 s the gap is 1 s. At 1.5 s it reverses sign.
    let nonlinear = uncertain.replace(
        "offset + 1 s shared",
        "offset + 1 s + 4 * offset * (offset / (1 s) - 1) * (offset / (1 s) - 2) shared",
    );
    write(root, LAB, &nonlinear, STUDY);
    let result = check(root, COVERAGE, PAIR);
    let forecast = &result["forecast"];
    let shifted = &forecast["predictions"]["shifted"];
    assert!(shifted.get("affine").is_none(), "{result}");
    let points = shifted["points"].as_array().unwrap();
    assert_eq!(points.len(), 3);
    assert!(points.iter().all(|p| p["value"] == "1"));
    assert_eq!(forecast["comparison"]["result"], "unresolved");
    let report = check(root, COVERAGE, &["--suggest"]);
    assert_eq!(report["suggestions"]["shortlist"], json!([]));
    assert_eq!(
        report["suggestions"]["differences"][LABEL]["next"],
        "refine_bounds_or_find_witness"
    );
}

#[test]
fn an_artifact_read_only_by_the_control_still_enters_the_sample_review() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    fs::write(
        root.join("values.csv"),
        "id,value,weight\na,0.015,2\nb,0.01,-1\n",
    )
    .unwrap();
    fs::write(
        root.join("rows.json"),
        r#"{"schema_version":"plumb.axis_manifest/v1","id":"values","items":[
        {"id":"a","role":"initial","unit":"s","coordinate":""},
        {"id":"b","role":"initial","unit":"s","coordinate":""}
    ]}"#,
    )
    .unwrap();
    let lab = format!(
        r#"{LAB}
artifact row_axis: Axes from "rows.json"
artifact measured: CSV[s, Dimensionless] layout table labels "id" from "values.csv" axes row_axis rows 2
def estimate: s = sum(r in measured, r["value"] * r["weight"])
"#
    );
    let models = MODELS.replace("reference = 0 s", "reference = estimate");
    write(root, &lab, &models, STUDY);
    let result = check(root, FORECAST, &[]);
    assert_eq!(result["sample"]["status"], "unknown", "{result}");
    assert_eq!(
        result["coverage"]["forecast"]["predictions"]["common"]["inputs"],
        json!(["lab.measured"])
    );
    assert_eq!(result["sample"]["unreviewed"], json!(["lab.measured"]));
    let disclosed = STUDY.replace(
        "  forecast",
        "  identity lab.measured = [\"repeat\"]\n  forecast",
    );
    write(root, &lab, &models, &disclosed);
    let checked = check(root, FORECAST, &[]);
    assert_eq!(checked["sample"]["status"], "reused");
    assert_eq!(checked["sample"]["shared_datasets"], json!(["repeat"]));
}
#[test]
fn paired_role_labels_cannot_clear_a_release_or_unmatched_catalogue_ids() {
    use plumb::runner::{lineage::inventory, load_receipt};
    use std::collections::BTreeSet;
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(root, LAB, MODELS, STUDY);
    let initial = check(root, FORECAST, &["--out", "saved"]);
    assert_eq!(initial["sample"]["status"], "no_declared_overlap");
    let study = inventory(&root.join("paired.plumb")).unwrap().study;
    let design = study.forecast.as_ref().unwrap();
    let receipt = load_receipt(&root.join("saved/null/receipt.json")).unwrap();
    let mut finding = receipt.body.findings["bench::known"].clone();
    let ids = Some(BTreeSet::from(["old_object_1".into()]));
    finding.observed[0]
        .lineage
        .objects
        .insert("clock_log".into(), ids.clone());
    let review = study.sample_review(design, std::iter::once(&finding), std::iter::empty());
    assert_eq!(review.status, "unknown");
    assert!(review.unverified_object_catalogues.contains("clock_log"));
    finding.observed[0]
        .lineage
        .releases
        .insert("repeat23".into(), ids);
    let repeated = study.sample_review(design, std::iter::once(&finding), std::iter::empty());
    assert_eq!(repeated.status, "reused");
    assert!(repeated.shared_releases.contains("repeat23"));
}
const PARAMETERS: &str = r#"import lab
theory common {
  param offset in [-1000,1000] ms
  predict initial = 0 s
  predict echo = offset
  predict reference = offset
}
theory shifted extends common {
  override predict echo = offset + 1 s
}
"#;

#[test]
fn find_a_parameter_control_without_a_declared_bias_and_verify_the_same_study() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    write(root, LAB, PARAMETERS, STUDY);
    let search = &check(root, COVERAGE, &["--suggest"])["suggestions"];
    for role in ["lab::echo", "lab::reference"] {
        let row = &search["roles"][role];
        assert_eq!(row["comparisons"][0]["result"], "overlap", "{search}");
        assert_eq!(
            row["predictions"]["common"]["affine"]["coefficients"]["offset"]["coefficient"],
            "1/1000"
        );
    }
    assert_eq!(search["shortlist"][0]["role"], LABEL, "{search}");
    let row = &search["differences"][LABEL];
    assert_eq!(row["comparisons"][0]["gap_lower"], "1");
    let prediction = &row["predictions"]["shifted"];
    assert_eq!(prediction["biases"], json!({}));
    assert_eq!(
        prediction["affine"],
        json!({
            "intercept":"1", "coefficients": {
                "offset":{"coefficient":"0", "component_loadings":["1/1000","1/1000"]}
            }
        })
    );
    let report = check(root, FORECAST, &[]);
    assert_eq!(
        report["coverage"]["forecast"]["predictions"], row["predictions"],
        "{report}"
    );
    assert_eq!(report["power"]["verdict"], "sufficient");

    let partial = PARAMETERS.replace("reference = offset", "reference = 3 * offset / 4");
    write(root, LAB, &partial, STUDY);
    let row = &check(root, COVERAGE, &["--suggest"])["suggestions"]["differences"][LABEL];
    assert_eq!(row["comparisons"][0]["gap_lower"], "1/2", "{row}");
    let prediction = &row["predictions"]["shifted"];
    assert_eq!(
        prediction["affine"]["coefficients"]["offset"]["coefficient"],
        "1/4000"
    );
    assert_eq!(prediction["nominal"], json!({"lo":"3/4", "hi":"5/4"}));
}

#[test]
fn separate_parameters_or_opposite_responses_do_not_cancel() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    for model in [
        PARAMETERS.replace(
            "predict reference = offset",
            "param second in [-1000,1000] ms\n  predict reference = second",
        ),
        PARAMETERS.replace("reference = offset", "reference = -offset"),
    ] {
        write(root, LAB, &model, STUDY);
        let search = &check(root, COVERAGE, &["--suggest"])["suggestions"];
        assert_eq!(search["shortlist"], json!([]), "{search}");
        assert_eq!(search["differences"], json!({}));
        let f = &check(root, COVERAGE, PAIR)["forecast"];
        assert_eq!(
            f["predictions"]["shifted"]["nominal"],
            json!({"lo":"-1","hi":"3"}),
            "{f}"
        );
        assert_ne!(f["comparison"]["result"], "separated");
    }
}
#[test]
fn a_fitted_coordinate_can_cancel_through_an_inherited_rule() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let lab = format!(
        "{LAB}\nrole auxiliary: s\nrule normalize: (auxiliary) -> reference = auxiliary / 2\n"
    );
    let model = PARAMETERS
        .replace("[-1000,1000]", "[-5000,5000]")
        .replace("predict initial = 0 s", "predict initial = offset")
        .replace(
            "predict reference = offset",
            "predict auxiliary = 2 * offset",
        );
    write(root, &lab, &model, STUDY);
    let search = &check(root, COVERAGE, &["--suggest"])["suggestions"];
    let role = &search["roles"]["lab::reference"]["predictions"]["shifted"];
    assert_eq!(
        role["parameters"]["offset"]["narrowed_by"], "bench::known",
        "{search}"
    );
    assert_eq!(role["route"]["lab::reference"], "lab::normalize");
    assert_eq!(
        role["affine"]["coefficients"]["offset"]["coefficient"],
        "1/1000"
    );
    assert_eq!(
        search["differences"][LABEL]["comparisons"][0]["gap_lower"],
        "1"
    );
    assert_eq!(check(root, FORECAST, &[])["power"]["verdict"], "sufficient");
}
