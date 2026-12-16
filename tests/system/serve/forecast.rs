use super::{Session, cli};
use plumb::runner::lock_dir;
use serde_json::{Value, json};
use std::fs;
use tempfile::tempdir;

const LAB: &str = r#"role history: mag
role future: mag
role future_neg: mag
role guarded: mag
role positive: mag
assumption calibration.old: regime "Fixed calibration"
bounded host_error: abs(delta) <= 0.003 mag
rule inverse: (future) -> future_neg = -future
rule special: (future) -> guarded requires calibration.old = future
rule nonnegative: (future) -> positive valid when future >= 0 mag = future
measurement training: history = 0 +- 0.001 mag
scope known { check base: training accept chi2 <= 1 }
"#;
const THEORIES: &str = r#"import lab
theory uniform {
  predict history = 0 mag
  predict future = 0 mag shared host_error along 2
}
theory force {
  predict history = 0 mag
  predict future = 0.01290212 mag shared host_error along 2
}
theory traced {
  param x: mag in [-0.01 mag,0.01 mag]
  predict history = x
  predict future = x + 0.02 mag
}
theory constant {
  predict history = 0 mag
  predict future = 0.012 mag
}
theory partial { predict history = 0 mag }
theory environment {
  param e: mag in [0 mag,0.02580424 mag]
  predict history = 0 mag
  predict future = e
}
theory reused {
  predict history = 0 mag shared host_error along 1
  predict future = 0 mag shared host_error along 2
}
theory cancellation {
  predict history = 0 mag
  predict future = 0 mag shared host_error along 2 shared host_error along -2
}
theory uncertain {
  param g in [-1,1]
  predict history = 0 mag
  predict future = (g - g + 1) * 0.012 mag
}
theory curved {
  param g in [-1,1]
  predict history = 0 mag
  predict future = (g * (g - 1) + 1) * 0.012 mag
}
theory wrong {
  predict history = 1 mag
  predict future = 0 mag
}
theory negative {
  predict history = 0 mag
  predict future = -1 mag
}
"#;

#[test]
fn prospective_separation_and_constructive_overlap_are_distinct_from_fit_and_feasibility() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    let write = |lab: &str| {
        fs::write(root.join("lab.plumb"), lab).unwrap();
        fs::write(root.join("models.plumb"), THEORIES).unwrap();
        lock_dir(root).unwrap();
    };
    write(LAB);
    let command = [
        "coverage",
        "models.plumb",
        "--scope",
        "known",
        "--theory",
        "uniform",
        "--theory",
        "force",
        "--forecast",
        "future",
    ];
    let first = cli(root, &cache, &command);
    let f = &first["forecast"];
    assert_eq!(
        f["comparison"],
        json!({"result":"separated","higher":"force","gap_lower":"22553/25000000"}),
        "{first}"
    );
    assert_eq!(f["predictions"]["uniform"]["outer"]["hi"], "3/500");
    assert_eq!(
        f["predictions"]["force"]["nominal"]["lo"],
        "322553/25000000"
    );
    let mut session = Session::start(root, &cache);
    let query = |a: &str, b: &str, role: &str| json!({"target":"models.plumb","theories":[a,b],"scope":"known","forecast":role});
    let params = query("uniform", "force", "future");
    assert_eq!(session.call(1, "coverage", params.clone())["result"], first);
    let mut forecast = |i: u64, a: &str, b: &str, role: &str| -> Value {
        session.call(i, "coverage", query(a, b, role))["result"]["forecast"].take()
    };
    let env = forecast(2, "environment", "force", "future");
    assert_eq!(env["comparison"]["result"], "overlap");
    assert_eq!(env["comparison"]["value"], "322553/25000000");
    let endpoint = forecast(3, "environment", "uniform", "future");
    assert_eq!(endpoint["comparison"]["result"], "overlap");
    let i = endpoint["comparison"]["point_indices"]["environment"]
        .as_u64()
        .unwrap() as usize;
    assert_eq!(
        endpoint["predictions"]["environment"]["points"][i]["parameters"]["e"],
        "0"
    );
    let tied = forecast(4, "cancellation", "uniform", "future");
    assert_eq!(
        tied["predictions"]["cancellation"]["outer"],
        json!({"lo":"0","hi":"0"})
    );
    let reused = forecast(5, "reused", "uniform", "future");
    assert_eq!(
        reused["predictions"]["reused"]["biases"]["lab::host_error"]["used_in_audit"],
        true
    );
    assert_eq!(reused["comparison"]["result"], "unresolved");
    let uncertain = forecast(6, "uncertain", "uniform", "future");
    assert_eq!(uncertain["comparison"]["result"], "separated");
    assert_eq!(uncertain["comparison"]["gap_lower"], "3/500");
    assert_eq!(
        uncertain["predictions"]["uncertain"]["affine"],
        json!({"intercept":"3/250","coefficients":{}})
    );
    assert_eq!(uncertain["unavailable"], json!({}));
    let curved = forecast(30, "curved", "uniform", "future");
    assert_eq!(curved["comparison"]["result"], "unresolved");
    assert!(curved["predictions"]["curved"].get("affine").is_none());
    let narrowed = forecast(7, "constant", "traced", "future_neg");
    assert_eq!(
        narrowed["predictions"]["traced"]["parameters"]["x"]["narrowed_by"],
        "known::base"
    );
    assert_eq!(
        narrowed["predictions"]["traced"]["points"][0]["parameters"]["x"],
        "0"
    );
    assert_eq!(narrowed["comparison"]["higher"], "constant");
    for (i, name, role, why) in [
        (8, "partial", "future", "no prediction"),
        (9, "wrong", "future", "contradicted"),
        (10, "uniform", "future_neg", "intermediate bounded shift"),
        (11, "negative", "guarded", "calibration.old"),
        (12, "negative", "positive", "nonnegative"),
        (13, "traced", "unknown", "unknown forecast role"),
    ] {
        let rejected = forecast(i, name, "constant", role);
        assert_eq!(rejected["comparison"]["result"], "unresolved", "{rejected}");
        assert!(
            rejected["unavailable"][name]
                .as_str()
                .is_some_and(|s| s.contains(why)),
            "{rejected}"
        );
    }
    let strict = LAB.replace("<= 0.003", "< 0.00322553");
    write(&strict);
    let edge = forecast(14, "force", "uniform", "future");
    assert_eq!(edge["comparison"]["result"], "unresolved", "{edge}");
    write(&LAB.replace("0.003 ", "0.00325 "));
    let blurred = forecast(15, "uniform", "force", "future");
    assert_eq!(blurred["comparison"]["result"], "overlap");
    assert_eq!(
        blurred["comparison"]["adjustments"]["force"]["lab::host_error"],
        "-322553/100000000"
    );
    assert_eq!(
        blurred["comparison"]["adjustments"]["uniform"]["lab::host_error"],
        "322553/100000000"
    );
    session.finish();
    assert_eq!(
        cli(
            root,
            &cache,
            &[
                "coverage",
                "models.plumb",
                "--scope",
                "known",
                "--forecast",
                "future"
            ]
        )["exit_code"],
        2
    );
}

const SAMPLE: &str = r#"study blind {
  datasets ["training", "future"]
  reviewed lab.training
  identity lab.training = ["training"]
  forecast future against known {
    null uniform
    alternative varying
    unit "mag"
    sample "run22" uses ["future"]
    selection "Fixed before reading the new measurements"
    row "target" weight 1
    row "control" weight -1
    bias 0.003
    effect "common" bound 1 along [1, 1]
    gaussian independent sigma 0.001 repeats 1
    size 0.005 power 0.90
  }
}
"#;
const MODELS: &str = r#"import lab
theory uniform {
  predict history = 0 mag
  predict future = 0 mag
}
theory varying {
  predict history = 0 mag
  predict future = 0.02 mag
}
"#;
fn setup(path: &std::path::Path) {
    fs::write(path.join("lab.plumb"), LAB).unwrap();
    fs::write(path.join("models.plumb"), MODELS).unwrap();
    fs::write(path.join("study.plumb"), SAMPLE).unwrap();
    lock_dir(path).unwrap();
}

#[test]
fn a_common_target_must_be_attainable_throughout_an_enclosed_point_value() {
    use plumb::evaluate::num::{q_from_str, q_rat};
    let dir = tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    setup(root);
    let run = |models: &str, study: &str| {
        fs::write(root.join("models.plumb"), models).unwrap();
        fs::write(root.join("study.plumb"), study).unwrap();
        lock_dir(root).unwrap();
        cli(
            root,
            &cache,
            &[
                "forecast",
                "models.plumb",
                "--study",
                "study.plumb",
                "--locked",
            ],
        )
    };
    let irrational = MODELS.replace("0.02 mag", "sqrt(2) * 0.01 mag");
    let separated = run(&irrational, SAMPLE);
    assert_eq!(
        separated["power"]["comparison"]["result"], "separated",
        "{separated}"
    );
    let blurred = run(&irrational, &SAMPLE.replace("bias 0.003", "bias 0.004"));
    let c = &blurred["power"]["comparison"];
    assert_eq!(
        blurred["power"]["verdict"], "indistinguishable_pair",
        "{blurred}"
    );
    assert_eq!(c["result"], "overlap");
    let points = &blurred["coverage"]["forecast"]["predictions"]["varying"]["points"];
    let centre = &points[c["point_indices"]["varying"].as_u64().unwrap() as usize]["value"];
    let q = |s: &Value| q_from_str(s.as_str().unwrap()).unwrap();
    let common = q(&c["value"]);
    assert!(q(&centre["lo"]) < q(&centre["hi"]));
    let u = &c["adjustments"]["uniform"];
    assert_eq!(q(&u["row:target"]) - q(&u["row:control"]), common);
    let offsets = &c["adjustments"]["varying"];
    assert_eq!(offsets["effect:common"], "0");
    for (row, sign, ends) in [
        ("row:target", 1, ["hi", "lo"]),
        ("row:control", -1, ["lo", "hi"]),
    ] {
        let change = &offsets[row];
        let factor = q(&change["per_unit_gap"]);
        assert_eq!(factor, q_rat(sign, 2));
        for (end, input) in ["lo", "hi"].into_iter().zip(ends) {
            let delta = q(&change["range"][end]);
            assert_eq!(delta, &factor * (&common - q(&centre[input])));
            assert!(-q_rat(4, 1000) <= delta && delta <= q_rat(4, 1000));
        }
    }
    // Intersecting numerical enclosures alone do not supply a rational target.
    let close = irrational.replace("future = 0 mag", "future = sqrt(2) * 0.01 mag");
    let unresolved = run(&close, &SAMPLE.replace("bias 0.003", "bias 0"));
    assert_eq!(unresolved["power"]["verdict"], "unresolved", "{unresolved}");
    assert!(unresolved["power"]["test"].is_null());
}

#[test]
fn a_design_checks_size_power_correlation_and_reuse_independently() {
    use plumb::evaluate::num::{q_from_str, q_rat};
    let dir = tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    setup(root);
    let study = root.join("study.plumb");
    let forecast = cli(
        root,
        &cache,
        &["forecast", "models.plumb", "--study", "study.plumb"],
    );
    let p = &forecast["power"];
    assert_eq!(p["verdict"], "sufficient", "{forecast}");
    assert_eq!(p["absolute_weight_sum"], "2");
    assert_eq!(p["signed_weight_sum"], "0");
    assert_eq!(p["per_model_allowance"], "3/500");
    assert_eq!(p["row_bias_limits"]["contact"], "1/200");
    assert_eq!(p["row_bias_limits"]["inclusive"], true);
    let bias = q_from_str(p["row_bias_limits"]["sufficient"].as_str().unwrap()).unwrap();
    assert!(q_rat(36, 10000) < bias && bias < q_rat(37, 10000));
    assert_eq!(p["comparison"]["gap_lower"], "1/125");
    assert_eq!(
        forecast["design"]["forecast"]["effects"]["common"]["loading"],
        "0"
    );
    assert_eq!(forecast["sample"]["status"], "no_declared_overlap");
    assert_eq!(p["test"]["sufficient_repeats"], "1");
    assert!(q_from_str(p["test"]["power_lower"].as_str().unwrap()).unwrap() >= q_rat(9, 10));
    assert_eq!(
        forecast["coverage"]["sources"].as_object().unwrap().len(),
        2
    );
    assert_eq!(forecast["coverage"]["artifacts"], json!([]));
    let mut session = Session::start(root, &cache);
    let mut i = 0;
    let mut query = |text: &str| {
        fs::write(&study, text).unwrap();
        i += 1;
        session.call(
            i,
            "forecast",
            json!({"target":"models.plumb","study":"study.plumb"}),
        )
    };
    assert_eq!(query(SAMPLE)["result"], forecast);
    let weak = SAMPLE.replace("0.001 ", "0.003 ");
    let shortfall = query(&weak);
    assert_eq!(
        shortfall["result"]["power"]["verdict"],
        "precision_shortfall"
    );
    assert_eq!(
        shortfall["result"]["power"]["test"]["minimum_repeats_for_envelopes"],
        "5"
    );
    let more = query(&weak.replace("repeats 1", "repeats 5"));
    assert_eq!(more["result"]["power"]["verdict"], "sufficient");
    assert_eq!(
        more["result"]["power"]["per_model_allowance"],
        p["per_model_allowance"]
    );
    let unknown = query(&SAMPLE.replace("independent", "arbitrary"));
    assert_eq!(
        unknown["result"]["design"]["forecast"]["variance_factor"],
        "4"
    );
    let paired = query(&SAMPLE.replace("independent", "correlation [[1, 1], [1, 1]]"));
    assert_eq!(paired["result"]["power"]["standard_error_upper"], "0");
    assert_eq!(paired["result"]["power"]["test"]["power_lower"], "1");
    assert_eq!(
        paired["result"]["power"]["row_bias_limits"],
        json!({"contact":"1/200", "sufficient":"1/200", "inclusive":false})
    );
    let touching = query(&SAMPLE.replace("bias 0.003", "bias 0.005"));
    assert_eq!(
        touching["result"]["power"]["verdict"],
        "indistinguishable_pair"
    );
    assert_eq!(
        touching["result"]["power"]["row_bias_limits"],
        p["row_bias_limits"]
    );
    let unequal = query(&SAMPLE.replace("independent", "correlation [[1, -1/2], [-1/2, 1]]"));
    assert_eq!(
        unequal["result"]["design"]["forecast"]["variance_factor"],
        "3"
    );
    let confounded = query(&SAMPLE.replace("[1, 1]", "[1, 0]"));
    assert_eq!(
        confounded["result"]["power"]["verdict"],
        "indistinguishable_pair"
    );
    assert!(confounded["result"]["power"]["test"].is_null());
    assert!(confounded["result"]["power"]["row_bias_limits"].is_null());
    let reversed = query(
        &SAMPLE
            .replace("null uniform", "null varying")
            .replace("alternative varying", "alternative uniform"),
    );
    assert_eq!(
        reversed["result"]["power"]["test"]["reject_null_if"],
        "less_than"
    );
    let seen = query(&SAMPLE.replace("uses [\"future\"]", "uses [\"training\"]"));
    assert_eq!(seen["result"]["sample"]["status"], "reused");
    assert_eq!(seen["result"]["power"], *p);
    let incomplete = query(&SAMPLE.replace("  reviewed lab.training\n", ""));
    assert_eq!(incomplete["result"]["sample"]["status"], "unknown");
    let published=query(&SAMPLE.replace("  reviewed","  source previous pin \"old calibration\"\n  fit published from previous uses [\"future\"]\n  reviewed"));
    assert_eq!(published["result"]["sample"]["status"], "reused");
    session.finish();
}

#[test]
fn malformed_designs_fail_before_producing_a_test() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    setup(root);
    let study = root.join("study.plumb");
    let mut session = Session::start(root, &root.join("cache"));
    for (id, (from, to)) in [
        ("0.003", "-1"),
        ("0.003", "1/0"),
        ("size 0.005", "size 0.5"),
        ("power 0.90", "power 1"),
        ("repeats 1", "repeats 1/2"),
        ("independent", "correlation [[1, 2], [2, 1]]"),
        ("independent", "correlation [[1, 0], [1, 1]]"),
        ("independent", "correlation [[1]]"),
        ("unit \"mag\"", "unit \"kg\""),
        ("selection \"Fixed", "selection \"Other\" selection \"Fixed"),
        ("\"target\" weight", "\"control\" weight"),
        ("uses [\"future\"]", "uses [\"elsewhere\"]"),
        ("along [1, 1]", "along [1]"),
        ("alternative varying", "alternative uniform"),
        ("bias 0.003", ""),
    ]
    .into_iter()
    .enumerate()
    {
        fs::write(&study, SAMPLE.replace(from, to)).unwrap();
        let error = session.call(
            id as u64 + 1,
            "forecast",
            json!({"target":"models.plumb","study":"study.plumb"}),
        );
        assert_eq!(error["exit_code"], 2, "{from} -> {to} {error}");
    }
    session.finish();
}

const CSV: &str =
    "release,row,repeat,unit,value\nrun22,control,1,mag,0.101\nrun22,target,1,mag,0.121\n";

#[test]
fn forecast_commitment_precedes_outcomes_and_preserves_both_audits() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    setup(root);
    let run = |extra: &[&str]| {
        cli(
            root,
            &cache,
            &[
                &[
                    "forecast",
                    "models.plumb",
                    "--study",
                    "study.plumb",
                    "--locked",
                ][..],
                extra,
            ]
            .concat(),
        )
    };
    let before = run(&["--out", "saved"]);
    let commitment = before["commitment_sha256"].as_str().unwrap();
    assert_eq!(commitment.len(), 64);
    assert_eq!(before["verified"], false);
    assert!(before["score"].is_null());
    let saved = root.join("saved");
    let read = |name: &str| fs::read_to_string(saved.join(name)).unwrap();
    assert_eq!(read("commitment.sha256").trim(), commitment);
    assert_eq!(
        serde_json::from_str::<Value>(&read("forecast.json")).unwrap(),
        before
    );
    assert_eq!(read("sources/study.plumb.txt"), SAMPLE);
    assert_eq!(read("sources/candidate.plumb.txt"), MODELS);
    assert_eq!(read("sources/library.lab.plumb.txt"), LAB);
    for (name, t) in [("null", "uniform"), ("alternative", "varying")] {
        let receipt = plumb::runner::load_receipt(&saved.join(name).join("receipt.json")).unwrap();
        assert_eq!(
            receipt.envelope.body_sha256,
            before["coverage"]["theories"][t]["requirements"]["provenance"]["body_sha256"]
        );
        assert!(saved.join(name).join("report.md").is_file());
    }
    assert_eq!(run(&["--out", "saved"])["exit_code"], 2);
    assert_eq!(read("commitment.sha256").trim(), commitment);
    let replay = run(&["--verify", commitment, "--no-cache"]);
    assert_eq!(replay["verified"], true, "{replay}");
    assert_eq!(replay["score"], Value::Null);
    let mut server = Session::start(root, &cache);
    let params = json!({"target":"models.plumb","study":"study.plumb","locked":true,"verify":commitment,"outcomes":"new.csv"});
    let mut bad = params.clone();
    bad["verify"] = json!("0".repeat(64));
    let mismatch = server.call(1, "forecast", bad);
    assert_eq!(mismatch["exit_code"], 2, "{mismatch}");
    assert!(
        mismatch["result"]["message"]
            .as_str()
            .is_some_and(|s| s.contains("commitment mismatch")),
        "{mismatch}"
    );
    let mut no_verify = params.clone();
    no_verify.as_object_mut().unwrap().remove("verify");
    assert_eq!(server.call(2, "forecast", no_verify)["exit_code"], 2);
    let outcome = root.join("new.csv");
    fs::write(&outcome, CSV).unwrap();
    let scored = run(&["--verify", commitment, "--outcomes", "new.csv"]);
    assert_eq!(scored["verified"], true, "{scored}");
    assert_eq!(scored["commitment_sha256"], commitment);
    assert_eq!(scored["score"]["decision"], "reject_null");
    assert_eq!(scored["score"]["statistic"], "1/50");
    assert_eq!(
        scored["score"]["within_prediction_region"],
        json!({"uniform":false,"varying":true})
    );
    assert_eq!(server.call(3, "forecast", params.clone())["result"], scored);
    fs::write(&outcome, CSV.replace("0.121", "0.101")).unwrap();
    let zero = server.call(4, "forecast", params.clone());
    assert_eq!(zero["result"]["score"]["decision"], "do_not_reject_null");
    assert_ne!(
        zero["result"]["score"]["outcomes_sha256"],
        scored["score"]["outcomes_sha256"]
    );
    fs::write(&outcome, CSV.replace("0.121", "20")).unwrap();
    assert_eq!(
        server.call(5, "forecast", params.clone())["result"]["score"]["within_prediction_region"],
        json!({"uniform":false,"varying":false})
    );
    for (i, bad) in [
        CSV.replace("mag", "kg"),
        CSV.replace("target", "unknown"),
        CSV.replace("run22", "run21"),
        CSV.replace("target", "control"),
        CSV.replace(",1,", ",2,"),
        CSV.replace("0.121", "NaN"),
        CSV.replace("value", "value,value"),
        CSV.replace("run22,target,1,mag,0.121\n", ""),
        format!("{CSV}run22,target,1,mag,0.121\n"),
    ]
    .into_iter()
    .enumerate()
    {
        fs::write(&outcome, bad).unwrap();
        assert_eq!(
            server.call(i as u64 + 6, "forecast", params.clone())["exit_code"],
            2
        );
    }
    fs::remove_file(outcome).unwrap();
    for (n, file, contents) in [
        (20, "models.plumb", MODELS.replace("0.02 mag", "0.025 mag")),
        (21, "lab.plumb", LAB.replace("0.001 mag", "0.002 mag")),
        (22, "study.plumb", SAMPLE.replace("0.90", "0.85")),
        (23, "study.plumb", SAMPLE.replace("target", "changed")),
    ] {
        setup(root);
        fs::write(root.join(file), contents).unwrap();
        lock_dir(root).unwrap();
        let changed = server.call(n, "forecast", params.clone());
        assert_eq!(changed["exit_code"], 2);
        assert!(
            changed["result"]["message"]
                .as_str()
                .is_some_and(|s| s.contains("commitment mismatch")),
            "{changed}"
        );
    }
    server.finish();
}

#[test]
fn accepted_audits_on_different_measurements_cannot_support_a_joint_forecast() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    setup(root);
    let library = LAB.replace(
        "measurement training: history = 0 +- 0.001 mag",
        "role alternate: mag\nassumption regime.compression: regime\ninference training: history = 0 +- 0.001 mag { conditioned on compressed requires regime.compression }\nmeasurement deep: alternate = 1 +- 1 mag { supersedes training when not regime.compression }",
    ).replace("scope known {", "scope known { allow regime.compression");
    let proposals = MODELS
        .replace(
            "theory uniform {",
            "theory uniform {\n  assume regime.compression",
        )
        .replace(
            "theory varying {",
            "theory varying {\n  predict alternate = 1 mag",
        );
    fs::write(root.join("lab.plumb"), library).unwrap();
    fs::write(root.join("models.plumb"), proposals).unwrap();
    lock_dir(root).unwrap();
    let args = [
        "forecast",
        "models.plumb",
        "--study",
        "study.plumb",
        "--locked",
    ];
    let report = cli(root, &cache, &args);
    let f = &report["coverage"]["forecast"];
    assert_eq!(f["predictions"].as_object().unwrap().len(), 2);
    assert_eq!(f["unavailable"], json!({}));
    assert_eq!(f["comparison"]["result"], "unresolved");
    assert!(f["evidence_mismatches"]["known::base"].is_string());
    let search = cli(
        root,
        &cache,
        &["coverage", "models.plumb", "--scope", "known", "--suggest"],
    );
    let suggestions = &search["suggestions"];
    assert_eq!(
        suggestions["different_evidence"][0]["blocks"],
        f["evidence_mismatches"]
    );
    assert_eq!(suggestions["comparable_pairs"], json!([]));
    assert_eq!(suggestions["shortlist"], json!([]));
    assert_eq!(
        suggestions["roles"]["lab::future"]["comparisons"],
        json!([])
    );
    assert!(report["power"].is_null());
    assert!(report["commitment_sha256"].is_null());
    let refused = cli(root, &cache, &[&args[..], &["--out", "saved"]].concat());
    assert_eq!(refused["exit_code"], 2);
    assert!(!root.join("saved").exists());
}

#[test]
fn scalar_forecasts_check_typed_rows_and_keep_the_source_in_sample_review() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    setup(root);
    fs::write(
        root.join("values.csv"),
        "id,value,weight\na,0.015,2\nb,0.01,-1\n",
    )
    .unwrap();
    fs::write(
        root.join("rows.json"),
        r#"{"schema_version":"plumb.axis_manifest/v1","id":"values","items":[
            {"id":"a","role":"history","unit":"mag","coordinate":""},
            {"id":"b","role":"history","unit":"mag","coordinate":""}
        ]}"#,
    )
    .unwrap();
    let lab = format!(
        r#"{LAB}
artifact row_axis: Axes from "rows.json"
artifact measured: CSV[mag, Dimensionless] layout table labels "id" from "values.csv" axes row_axis rows 2
def estimate: mag = sum(r in measured, r["value"] * r["weight"])
"#
    );
    fs::write(root.join("lab.plumb"), &lab).unwrap();
    let models = MODELS.replace("0.02 mag", "estimate");
    fs::write(root.join("models.plumb"), &models).unwrap();
    let study = SAMPLE.replace("forecast future", "forecast positive");
    let run = |source: &str| {
        fs::write(root.join("study.plumb"), source).unwrap();
        lock_dir(root).unwrap();
        cli(
            root,
            &cache,
            &[
                "forecast",
                "models.plumb",
                "--study",
                "study.plumb",
                "--locked",
            ],
        )
    };
    let checked = run(&study);
    let f = &checked["coverage"]["forecast"];
    assert_eq!(f["comparison"]["result"], "separated", "{checked}");
    assert_eq!(f["comparison"]["gap_lower"], "1/50");
    assert_eq!(
        f["predictions"]["varying"]["inputs"],
        json!(["lab.measured"])
    );
    assert_eq!(checked["sample"]["status"], "unknown");
    assert_eq!(checked["sample"]["unreviewed"], json!(["lab.measured"]));
    let reviewed = study.replace(
        "  forecast",
        "  identity lab.measured = [\"future\"]\n  forecast",
    );
    let reused = run(&reviewed);
    assert_eq!(reused["sample"]["status"], "reused", "{reused}");
    assert_eq!(reused["sample"]["shared_datasets"], json!(["future"]));
    fs::write(
        root.join("models.plumb"),
        models.replace("estimate", "estimate - 0.02 mag"),
    )
    .unwrap();
    assert_eq!(
        run(&study)["coverage"]["forecast"]["comparison"]["result"],
        "overlap"
    );
    fs::write(
        root.join("models.plumb"),
        models.replace("estimate", "-estimate"),
    )
    .unwrap();
    let result = run(&study);
    let f = &result["coverage"]["forecast"];
    assert_eq!(f["comparison"]["result"], "unresolved", "{result}");
    assert!(
        f["unavailable"]["varying"]
            .as_str()
            .is_some_and(|s| s.contains("nonnegative")),
        "{f}"
    );
    fs::write(
        root.join("models.plumb"),
        models.replace("estimate", r#"measured["value"]"#),
    )
    .unwrap();
    let implicit = run(&study);
    assert_eq!(implicit["exit_code"], 2, "{implicit}");
    assert!(
        implicit["message"]
            .as_str()
            .unwrap()
            .contains("fold row binder")
    );
    fs::write(root.join("models.plumb"), &models).unwrap();
    fs::write(root.join("lab.plumb"), lab.replace("CSV[mag,", "CSV[s,")).unwrap();
    let mismatch = run(&study);
    assert_eq!(mismatch["exit_code"], 2, "{mismatch}");
}

#[test]
fn outcome_bytes_already_in_a_development_artifact_are_refused_even_after_renaming() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    setup(root);
    fs::write(root.join("training.csv"), CSV).unwrap();
    fs::write(root.join("renamed.csv"), CSV).unwrap();
    fs::write(
        root.join("rows.json"),
        r#"{"schema_version":"plumb.axis_manifest/v1","id":"historical","items":[
            {"id":"run22/control/1/mag","role":"history","unit":"mag","coordinate":""},
            {"id":"run22/target/1/mag","role":"history","unit":"mag","coordinate":""}
        ]}"#,
    )
    .unwrap();
    fs::write(root.join("lab.plumb"),format!(r#"{LAB}
artifact row_axis: Axes from "rows.json"
artifact historical: CSV[mag] layout table labels "release", "row", "repeat", "unit" from "training.csv" axes row_axis rows 2
"#)).unwrap();
    lock_dir(root).unwrap();
    let args = [
        "forecast",
        "models.plumb",
        "--study",
        "study.plumb",
        "--locked",
    ];
    let report = cli(root, &cache, &args);
    assert_eq!(report["sample"]["status"], "no_declared_overlap");
    assert!(
        report["coverage"]["artifacts"]
            .as_array()
            .unwrap()
            .contains(&json!(plumb::evidence::sha256_hex(CSV.as_bytes())))
    );
    let digest = report["commitment_sha256"].as_str().unwrap();
    let scored = cli(
        root,
        &cache,
        &[
            &args[..],
            &["--verify", digest, "--outcomes", "renamed.csv"],
        ]
        .concat(),
    );
    assert_eq!(scored["exit_code"], 2);
    assert!(
        scored["message"]
            .as_str()
            .unwrap()
            .contains("already occur in the development inputs")
    );
}

#[test]
fn weight_constraints_check_feasibility_and_certify_only_the_declared_objective() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let cache = root.join("cache");
    setup(root);
    let three = SAMPLE
        .replace(
            "row \"control\" weight -1",
            r#"row "left" weight -1/2
    row "right" weight -1/2
    constraint "all" along [1,1,1] = 0 multiplier -1/2
    constraint "target" along [1,0,0] = 1 multiplier 3/2"#,
        )
        .replace("along [1, 1]", "along [1, 1, 1]");
    let mut server = Session::start(root, &cache);
    let mut n = 0;
    let mut run = |s: &str| {
        n += 1;
        fs::write(root.join("study.plumb"), s).unwrap();
        server.call(
            n,
            "forecast",
            json!({"target":"models.plumb","study":"study.plumb"}),
        )
    };
    let result = run(&three);
    let checked = &result["result"]["design"]["forecast"];
    assert_eq!(checked["weight_check"], "minimum_variance", "{result}");
    assert_eq!(checked["variance_factor"], "3/2");
    let unbalanced = three
        .replace("left\" weight -1/2", "left\" weight -1/4")
        .replace("right\" weight -1/2", "right\" weight -3/4");
    let feasible = unbalanced
        .replace(" multiplier -1/2", "")
        .replace(" multiplier 3/2", "");
    assert_eq!(
        run(&feasible)["result"]["design"]["forecast"]["weight_check"],
        "feasible"
    );
    let worst = unbalanced
        .replace("independent", "arbitrary")
        .replace("multiplier -1/2", "multiplier -1")
        .replace("multiplier 3/2", "multiplier 2");
    let certified = run(&worst);
    assert_eq!(
        certified["result"]["design"]["forecast"]["weight_check"],
        "minimum_worst_case_variance"
    );
    assert_eq!(
        certified["result"]["design"]["forecast"]["variance_factor"],
        "4"
    );
    let common = three
        .replace("independent", "correlation [[1,1,1],[1,1,1],[1,1,1]]")
        .replace("multiplier -1/2", "multiplier 0")
        .replace("multiplier 3/2", "multiplier 0");
    let singular = run(&common);
    assert_eq!(
        singular["result"]["design"]["forecast"]["weight_check"],
        "minimum_variance"
    );
    assert_eq!(
        singular["result"]["design"]["forecast"]["variance_factor"],
        "0"
    );
    let unused = worst
        .replace("weight -1/4", "weight 0")
        .replace("weight -3/4", "weight -1");
    assert_eq!(
        run(&unused)["result"]["design"]["forecast"]["weight_check"],
        "minimum_worst_case_variance"
    );
    for invalid in [
        unbalanced,
        feasible.replace("weight -3/4", "weight -1/2"),
        three.replace(" multiplier 3/2", ""),
        three.replace("multiplier 3/2", "multiplier 2"),
        three.replace("[1,1,1]", "[1,1]"),
        three.replace("constraint \"target\"", "constraint \"all\""),
        worst.replace("multiplier -1", "multiplier -2"),
        unused.replace("[1,1,1]", "[1,2,1]"),
        common.replace("multiplier 0", "multiplier 1"),
    ] {
        let rejected = run(&invalid);
        assert_eq!(rejected["exit_code"], 2, "{invalid}");
        assert!(rejected["result"]["power"].is_null());
    }
    server.finish();
}
