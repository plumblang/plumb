use super::*;

const BASE: &str = r#"
role distance : m
assumption cal.current : CalibrationAndInstrument "Reference photometer."
measurement obs: distance {
    value 2 m
    noise gaussian(sigma = 1 m) assuming cal.current
}
theory point { predict distance = 0 m }
compare score: obs ~ point accept chi2 <= 100 by gaussian_ldlt
"#;

fn save(server: &mut Session, root: &Path, name: &str, source: &str) -> Value {
    save_body(server, root, name, source)["findings"]["score"].take()
}

fn save_body(server: &mut Session, root: &Path, name: &str, source: &str) -> Value {
    fs::write(root.join("model.plumb"), source).unwrap();
    lock_dir(root).unwrap();
    let mut result = server.call(
        1,
        "check",
        json!({
            "target": "model.plumb", "locked": true, "out": name,
        }),
    );
    assert_eq!(result["exit_code"], 0, "{name}: {result}");
    result["result"]["body"].take()
}

fn compare(server: &mut Session, old: &str, new: &str, expected: &str) -> Value {
    let verdict = server.call(2, "compare", json!({"left": old, "right": new}));
    assert_eq!(verdict["exit_code"], 0, "{new}: {verdict}");
    let checks = &verdict["result"];
    assert_eq!(checks[0]["status"], expected, "{new}: {checks}");
    let changed = server.call(3, "diff", json!({"old": old, "new": new}));
    assert_eq!(changed["exit_code"], 0, "{new}: {changed}");
    let diff = &changed["result"];
    if expected == "refused" {
        assert_eq!(&diff["comparison_refusals"], checks, "{new}");
        assert!(!diff["scientific"].as_array().unwrap().is_empty(), "{new}");
    } else {
        assert_eq!(diff["comparison_refusals"], json!([]));
    }
    diff.clone()
}

#[test]
fn import_aliases_preserve_comparison_identity_without_merging_separate_observations() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    fs::write(root.join("observations.plumb"),
        "role distance: m\nmeasurement original: distance = 2 +- 1 m\nmeasurement second: distance = 2 +- 1 m\n"
    ).unwrap();
    let model = |import: &str, name: &str| {
        format!(
            "import observations ({import}, distance)\ntheory point {{ predict distance = 0 m }}\ncompare score: {name} ~ point accept chi2 <= 100 by gaussian_ldlt\n"
        )
    };
    let direct = save(&mut server, root, "direct", &model("original", "original"));
    let alias = save(
        &mut server,
        root,
        "alias",
        &model("original as renamed", "renamed"),
    );
    assert_eq!(direct["comparison_inputs"], alias["comparison_inputs"]);
    assert_eq!(direct["active_biases"], alias["active_biases"]);
    assert_eq!(direct["disposition"], alias["disposition"]);
    assert_eq!(
        compare(&mut server, "direct", "alias", "comparable")["scientific"],
        json!([])
    );
    save(
        &mut server,
        root,
        "second",
        &model("second as renamed", "renamed"),
    );
    compare(&mut server, "direct", "second", "refused");
}

#[test]
fn import_aliases_resolve_through_reductions_roles_correlations_and_named_cuts() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    let library = r#"
role distance: m
measurement far: distance = 5 +- 1 m
measurement near: distance = 3 +- 1 m
inference increment: distance { value far - near }
theory flat { predict distance = 0 m }
"#;
    for module in ["lab", "other"] {
        fs::write(root.join(format!("{module}.plumb")), library).unwrap();
    }
    let imports = "import lab (distance, far, near, increment, flat)";
    let aliases = "import lab (distance as height, far as x, near as y, increment as delta, flat)";
    for (name, body) in [
        (
            "stack",
            "compare score: increment ~ flat accept chi2 <= 90 by gaussian_ldlt",
        ),
        (
            "stage",
            "inference rise: distance { value far - near }\ncompare score: rise ~ flat accept chi2 <= 90 by gaussian_ldlt",
        ),
        (
            "joint",
            "correlated pair: far, near cov 0.5 m^2\ncompare score: far, near ~ flat accept chi2 <= 90 by gaussian_ldlt",
        ),
        (
            "graph",
            "compare score: far, near ~ flat accept far.chi2 <= 90 accept near.chi2 <= 60 by consistency_graph",
        ),
        (
            "conflict",
            "compare score: far, near ~ flat accept far.chi2 <= 10 by consistency_graph",
        ),
    ] {
        let direct = save(&mut server, root, name, &format!("{imports}\n{body}\n"));
        let model = body
            .replace("distance", "height")
            .replace("far", "x")
            .replace("near", "y")
            .replace("increment", "delta");
        let alias_name = format!("alias-{name}");
        let alias = save(
            &mut server,
            root,
            &alias_name,
            &format!("{aliases}\n{model}\n"),
        );
        assert_eq!(
            direct["comparison_inputs"], alias["comparison_inputs"],
            "{name}"
        );
        assert_eq!(
            direct["measures"]["chi2"], alias["measures"]["chi2"],
            "{name}"
        );
        if name == "conflict" {
            assert_eq!(alias["disposition"]["outcome"]["outcome"], "conflict");
            let verdict = server.call(2, "compare", json!({"left": name, "right": alias_name}));
            assert_eq!(verdict["result"][0]["status"], "refused");
        } else {
            compare(&mut server, name, &alias_name, "comparable");
        }
    }
    let model = "compare score: delta ~ flat accept chi2 <= 90 by gaussian_ldlt";
    let different = aliases.replace("import lab", "import other");
    save(
        &mut server,
        root,
        "different",
        &format!("{different}\n{model}\n"),
    );
    compare(&mut server, "stack", "different", "refused");
    server.finish();
}

#[test]
fn aliases_in_stated_premises_and_selection_respect_lexical_binders() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    let library = r#"
role signal
def low = 2
theory calibration { def eff = 0.8 }
def offset(x) = low + x
assumption calibrated: MathematicalPremise states forall x in [0, 1], offset(x) > 1
"#;
    fs::write(root.join("lab.plumb"), library).unwrap();
    let model = r#"
import lab (signal, low, calibration, calibrated)
condition test(S, B) = abs(S) <= B
measurement seen: signal = 2.5 +- 0.1 {
    select truncate latent coincidence(efficiency = calibration.eff)
    assuming calibrated
}
compare score: seen ~ test(4) accept excess <= low by postselected_bound
"#;
    let renamed = model
        .replace(
            "signal, low, calibration, calibrated",
            "signal as r, low as x, calibration as inst, calibrated as valid_cal",
        )
        .replace("seen: signal", "seen: r")
        .replace("calibration.eff", "inst.eff")
        .replace("assuming calibrated", "assuming valid_cal")
        .replace("<= low", "<= x");
    let direct = save(&mut server, root, "direct", model);
    let alias = save(&mut server, root, "alias", &renamed);
    assert_eq!(direct["comparison_inputs"], alias["comparison_inputs"]);
    compare(&mut server, "direct", "alias", "comparable");
    for (name, before, after) in [
        ("renamed", "low", "floor"),
        ("premise", "offset(x) > 1", "offset(x) > 0"),
        ("shadow", "low + x", "x + x"),
    ] {
        fs::write(root.join("lab.plumb"), library.replace(before, after)).unwrap();
        let changed = save(&mut server, root, name, &renamed.replace(before, after));
        assert_eq!(direct["measures"], changed["measures"]);
        compare(&mut server, "direct", name, "refused");
    }
    server.finish();
}

#[test]
fn aliases_of_shared_systematics_and_conditioning_preserve_their_owners() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    let library = r#"
role signal
assumption measured: RegimeApproximation "Applicable range."
bounded shift: abs(delta) <= 1 assuming measured
inference seen: signal = 2 +- 1 {
    conditioned on ref requires measured valid when predicted <= 5
}
"#;
    fs::write(root.join("lab.plumb"), library).unwrap();
    let model = |imports, premise, shift| {
        format!(
            "import lab (signal, seen, {imports})\n\
            theory point {{ predict signal = 0 shared {shift} along 1 assuming {premise} }}\n\
            compare score: seen ~ point accept chi2 <= 90 by bounded_gaussian\n"
        )
    };
    let source = model("measured, shift", "measured", "shift");
    let renamed = model("measured as range_ok, shift as bias", "range_ok", "bias");
    let direct = save(&mut server, root, "direct", &source);
    let alias = save(&mut server, root, "alias", &renamed);
    assert_eq!(direct["comparison_inputs"], alias["comparison_inputs"]);
    assert_eq!(direct["active_biases"], alias["active_biases"]);
    compare(&mut server, "direct", "alias", "comparable");
    fs::write(root.join("lab.plumb"), library.replace("<= 1", "<= 2")).unwrap();
    save(&mut server, root, "wider", &renamed);
    compare(&mut server, "direct", "wider", "refused");
    server.finish();
}

#[test]
fn locked_inputs_distinguish_the_question_from_the_candidate_and_the_score() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let cache = root.join(".cache");
    let mut server = Session::start(root, &cache);
    let base = save(&mut server, root, "base", BASE);
    let record = &base["disposition"]["outcome"]["record"];
    assert_eq!(record["value"], "4");
    assert_eq!(record["unit"], "1");
    assert_eq!(base["comparison_inputs"]["units"], json!(["m"]));
    for field in ["observation_sha256", "covariance_sha256", "axis_sha256"] {
        assert_eq!(record[field].as_str().unwrap().len(), 64, "{record}");
    }
    let inputs = &base["comparison_inputs"];
    for (name, source, score, field) in [
        (
            "mean",
            BASE.replace("value 2", "value 3"),
            "9",
            "data_sha256",
        ),
        (
            "sigma",
            BASE.replace("sigma = 1", "sigma = 2"),
            "1",
            "uncertainty_sha256",
        ),
        (
            "mirror",
            BASE.replace("value 2", "value -2"),
            "4",
            "data_sha256",
        ),
        ("unit", BASE.replace(" m", " km"), "4", "units"),
        (
            "role",
            BASE.replace("distance", "height"),
            "4",
            "rows_sha256",
        ),
        (
            "premise",
            BASE.replace("cal.current", "cal.prior"),
            "4",
            "conditions_sha256",
        ),
        (
            "meaning",
            BASE.replace("Reference", "Independent"),
            "4",
            "conditions_sha256",
        ),
        (
            "cut",
            BASE.replace("<= 100", "<= 90"),
            "4",
            "conditions_sha256",
        ),
    ] {
        let finding = save(&mut server, root, name, &source);
        assert_eq!(finding["measures"]["chi2"], score, "{name}: {finding}");
        assert_ne!(finding["comparison_inputs"][field], inputs[field], "{name}");
        let diff = compare(&mut server, "base", name, "refused");
        let path = format!("/body/findings/score/comparison_inputs/{field}");
        assert!(
            diff["scientific"]
                .as_array()
                .unwrap()
                .iter()
                .any(|c| c["path"] == path),
            "{diff}"
        );
        if name == "sigma" {
            assert_eq!(
                cli(root, &cache, &["compare", "base", name]),
                diff["comparison_refusals"]
            );
            assert_eq!(cli(root, &cache, &["diff", "base", name]), diff);
            assert_eq!(
                server.call(4, "replay", json!({"receipt":name}))["result"]["status"],
                "reproduced"
            );
        }
    }

    let candidate = BASE
        .replace("point", "alternative")
        .replace("= 0 m", "= 1 m");
    let other = save(&mut server, root, "candidate", &candidate);
    assert_eq!(other["measures"]["chi2"], "1");
    assert_eq!(&other["comparison_inputs"], inputs);
    let diff = compare(&mut server, "base", "candidate", "comparable");
    assert!(!diff["scientific"].as_array().unwrap().is_empty());
    assert_eq!(
        cli(root, &cache, &["compare", "base", "candidate"])[0]["status"],
        "comparable"
    );

    let edit = BASE.replace("value 2 m", "-- another line\n    value     2 m");
    save(&mut server, root, "layout", &edit);
    let diff = compare(&mut server, "base", "layout", "comparable");
    assert_eq!(diff["scientific"], json!([]));
    assert!(!diff["provenance"].as_array().unwrap().is_empty());

    let helper = format!(
        "def estimate = 1 m\ndef unused = 11\n{}",
        BASE.replace("= 0 m", "= estimate")
    );
    save(&mut server, root, "helper", &helper);
    compare(&mut server, "base", "helper", "comparable");
    save(
        &mut server,
        root,
        "unused",
        &helper.replace("unused = 11", "unused = 15"),
    );
    assert_eq!(
        compare(&mut server, "helper", "unused", "comparable")["scientific"],
        json!([])
    );

    let conflict = BASE.replace("<= 100", "<= 3");
    let rejected = save(&mut server, root, "conflict", &conflict);
    assert_eq!(rejected["disposition"]["outcome"]["outcome"], "conflict");
    save(
        &mut server,
        root,
        "same_score_conflict",
        &conflict.replace(" m", " km"),
    );
    compare(&mut server, "conflict", "same_score_conflict", "refused");
    let blocked = save(
        &mut server,
        root,
        "missing",
        &BASE.replace("predict distance = 0 m", ""),
    );
    assert_eq!(blocked["disposition"]["reason"], "missing_bridge");
    compare(&mut server, "base", "missing", "refused");
    server.finish();
}

#[test]
fn empirical_dependencies_follow_members_and_stated_premises_only_where_used() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    let source = r#"
role signal
def x = 20
theory point {
    def ceiling = 9
    def threshold = ceiling
    def floor = 2
    def unused = 40
    def estimate = 0
    predict signal = estimate
}
def cap = point.threshold
def calibrated(x) = point.floor + x
assumption positive: MathematicalPremise states forall x in [0, 1], calibrated(x) > 1
measurement seen: signal = 2 +- 1 { assuming positive }
compare score: seen ~ point accept chi2 <= cap by gaussian_ldlt
"#;
    let base = save(&mut server, root, "base", source);
    assert_eq!(base["measures"]["chi2"], "4");
    for (name, before, after) in [
        ("cut", "ceiling = 9", "ceiling = 5"),
        ("premise", "floor = 2", "floor = 0"),
        ("helper", "point.floor + x", "point.floor - x"),
    ] {
        let changed = save(&mut server, root, name, &source.replace(before, after));
        assert_eq!(changed["measures"], base["measures"]);
        assert_ne!(
            changed["comparison_inputs"]["conditions_sha256"],
            base["comparison_inputs"]["conditions_sha256"],
            "{name}"
        );
        compare(&mut server, "base", name, "refused");
    }
    let fresh = source
        .replace("x = 20", "x = 10")
        .replace("unused = 40", "unused = 30");
    save(&mut server, root, "unused", &fresh);
    assert_eq!(
        compare(&mut server, "base", "unused", "comparable")["scientific"],
        json!([])
    );
    let candidate = save(
        &mut server,
        root,
        "candidate",
        &source.replace("estimate = 0", "estimate = 1"),
    );
    assert_eq!(candidate["measures"]["chi2"], "1");
    compare(&mut server, "base", "candidate", "comparable");
    let conflict = save(
        &mut server,
        root,
        "conflict",
        &source.replace("ceiling = 9", "ceiling = 3"),
    );
    assert_eq!(conflict["disposition"]["outcome"]["outcome"], "conflict");
    compare(&mut server, "base", "conflict", "refused");
    server.finish();
}

#[test]
fn a_cut_using_a_table_length_depends_on_its_row_count_alone() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    let source = r#"
role signal
measurement seen: signal = 2 +- 1
theory point { predict signal = 0 }
table members(v)
  | first => 1
  | second => 2
compare score: seen ~ point accept chi2 <= 5 + len(members) by gaussian_ldlt
"#;
    for method in ["gaussian_ldlt", "consistency_graph"] {
        let input = source.replace("gaussian_ldlt", method);
        let shorter = format!("shorter-{method}");
        let edited = format!("edited-{method}");
        let base = save(&mut server, root, method, &input);
        let changed = save(
            &mut server,
            root,
            &shorter,
            &input.replace("| second => 2", ""),
        );
        assert_eq!(base["measures"]["chi2"], "4");
        assert_eq!(base["measures"], changed["measures"]);
        compare(&mut server, method, &shorter, "refused");
        save(
            &mut server,
            root,
            &edited,
            &input.replace("first => 1", "first => 20"),
        );
        compare(&mut server, method, &edited, "comparable");
    }
    server.finish();
}

#[test]
fn selection_efficiency_is_empirical_even_at_a_fixed_admissible_limit() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    let source = r#"
role signal
theory calibration { def eff = 0.8 }
condition test(S, B) = abs(S) <= B
measurement seen: signal = 2.5 +- 0.1 { select truncate latent coincidence(efficiency = calibration.eff) }
compare score: seen ~ test(4) accept excess <= 5 by postselected_bound
"#;
    let base = save(&mut server, root, "base", source);
    let changed = save(
        &mut server,
        root,
        "recalibrated",
        &source.replace("0.8", "0.9"),
    );
    assert_eq!(base["measures"]["excess"], "-15");
    assert_eq!(changed["measures"], base["measures"]);
    assert_ne!(
        base["comparison_inputs"]["rows_sha256"],
        changed["comparison_inputs"]["rows_sha256"]
    );
    compare(&mut server, "base", "recalibrated", "refused");
    let candidate = save(
        &mut server,
        root,
        "candidate",
        &source.replace("test(4)", "test(3)"),
    );
    assert_eq!(candidate["measures"]["excess"], "-5");
    compare(&mut server, "base", "candidate", "comparable");
    let invalid = save(&mut server, root, "invalid", &source.replace("0.8", "1.1"));
    assert_eq!(invalid["disposition"]["reason"], "domain_violation");
    compare(&mut server, "base", "invalid", "refused");
    server.finish();
}

#[test]
fn bound_tests_keep_the_observed_statistic_and_tail_but_allow_a_new_limit() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    let signed = r#"
role signal
measurement seen: signal = -3 +- 1
condition test(S, B) = S <= B
compare score: seen ~ test(1) accept excess <= 9 by gaussian_bound
"#;
    let original = save(&mut server, root, "signed", signed);
    assert_eq!(original["measures"]["excess"], "-4");
    for (name, change, excess, verdict) in [
        ("magnitude", "abs(S) <= B", "2", "refused"),
        ("lower", "S >= B", "4", "refused"),
        ("strict", "S < B", "-4", "refused"),
        ("reversed", "B >= S", "-4", "comparable"),
        ("affine", "-2*S >= -2*B", "-4", "comparable"),
        ("limit", "S <= 2*B", "-5", "comparable"),
    ] {
        let changed = save(&mut server, root, name, &signed.replace("S <= B", change));
        assert_eq!(changed["measures"]["excess"], excess, "{changed}");
        compare(&mut server, "signed", name, verdict);
    }

    let null = signed
        .replace(
            "= -3 +- 1",
            "{ value -3 noise published_null(sigma = 1, p_value = 0.02) }",
        )
        .replace(
            "excess <= 9 by gaussian_bound",
            "p_value >= 0.01 by published_null_test",
        );
    let magnitude = null.replace("S <= B", "abs(S) <= B");
    let left = save(&mut server, root, "null", &null);
    let right = save(&mut server, root, "absolute", &magnitude);
    assert_eq!(left["measures"]["p_value"], "1/50");
    assert_eq!(left["measures"], right["measures"]);
    assert_ne!(
        left["comparison_inputs"]["conditions_sha256"],
        right["comparison_inputs"]["conditions_sha256"]
    );
    compare(&mut server, "null", "absolute", "refused");
    let rejected = save(
        &mut server,
        root,
        "reject",
        &magnitude.replace("0.01", "0.05"),
    );
    assert_eq!(rejected["disposition"]["outcome"]["outcome"], "conflict");
    compare(&mut server, "null", "reject", "refused");
    server.finish();
}

#[test]
fn equal_bias_names_do_not_hide_widths_responses_or_prediction_uncertainty() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    let boxed = BASE
        .replace(
            "noise gaussian",
            "bounded sys: abs(delta) <= 1 m along 1\n    noise gaussian",
        )
        .replace("gaussian_ldlt", "bounded_gaussian");
    let small = save(&mut server, root, "small", &boxed);
    let large = save(
        &mut server,
        root,
        "large",
        &boxed.replace("<= 1 m", "<= 2 m"),
    );
    assert_eq!(small["measures"]["chi2"], json!({"lo":"1","hi":"9"}));
    assert_eq!(large["measures"]["chi2"], json!({"lo":"0","hi":"16"}));
    assert_eq!(small["active_biases"], large["active_biases"]);
    assert_eq!(
        small["disposition"]["outcome"]["record"]["covariance_sha256"],
        large["disposition"]["outcome"]["record"]["covariance_sha256"]
    );
    compare(&mut server, "small", "large", "refused");
    let limited = save(
        &mut server,
        root,
        "limited",
        &boxed.replace("<= 100", "<= 4"),
    );
    assert_eq!(
        limited["disposition"]["outcome"]["outcome"],
        "systematics_limited"
    );
    compare(&mut server, "small", "limited", "refused");

    let predicted = format!(
        "bounded shift: abs(delta) <= 1 m\n{}",
        BASE.replace("= 0 m", "= 0 m shared shift along 1")
    );
    let first = save(&mut server, root, "pred", &predicted);
    let second = save(
        &mut server,
        root,
        "reversed",
        &predicted.replace("along 1", "along -1"),
    );
    assert_eq!(first["measures"]["chi2"], second["measures"]["chi2"]);
    compare(&mut server, "pred", "reversed", "refused");

    let independent = format!(
        "assumption cal.offset: CalibrationAndInstrument \"Independent reference.\"\n{}",
        predicted.replace("<= 1 m", "<= 1 m assuming cal.offset")
    );
    save(&mut server, root, "original_shift", &independent);
    save(
        &mut server,
        root,
        "revised_shift",
        &independent.replace("Independent", "Revised"),
    );
    compare(&mut server, "original_shift", "revised_shift", "refused");

    let calibration = format!(
        "nuisance offset: m ~ gaussian(sigma = 1 m)\n{}",
        BASE.replace("value 2 m", "value 2 m shared offset along 1")
    );
    let first = save(&mut server, root, "gaussian", &calibration);
    let second = save(
        &mut server,
        root,
        "wider",
        &calibration.replacen("sigma = 1", "sigma = 2", 1),
    );
    assert_eq!(first["measures"]["chi2"], "2");
    assert_eq!(second["measures"]["chi2"], "4/5");
    compare(&mut server, "gaussian", "wider", "refused");
    server.finish();
}

const VECTOR: &str = r#"
role signal : Dimensionless
artifact row_axes: Axes from "rows.json"
artifact d: Table from "rows.table.json" axes row_axes
artifact c: Matrix from "c.json" axes row_axes
def keep = 0.5
measurement obs: Vector[row_axes, Dimensionless] {
  value d["signal"]
  noise gaussian(cov = c)
  select mask covariate d["flag"] < keep
}
theory zero { predict signal = 0 }
compare score: obs ~ zero accept chi2 <= 20 by gaussian_ldlt
"#;

fn vector_files(root: &Path) {
    fs::write(
        root.join("rows.json"),
        json!({
            "schema_version": "plumb.axis_manifest/v1", "id": "rows",
            "items": [
                {"id":"r1", "role":"signal", "unit":"1", "coordinate":"z=1"},
                {"id":"r2", "role":"signal", "unit":"1", "coordinate":"z=2"}
            ],
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        root.join("rows.table.json"),
        json!({
            "schema_version":"plumb.table/v1", "id":"t",
            "columns":["signal","repeat","flag"],
            "rows":[
                {"label":"r1","values":{"signal":"2","repeat":"2","flag":"0"}},
                {"label":"r2","values":{"signal":"2","repeat":"2","flag":"1"}}
            ],
        })
        .to_string(),
    )
    .unwrap();
    fs::write(
        root.join("c.json"),
        json!({
            "schema_version":"plumb.matrix/v1", "id":"cov", "labels":["r1","r2"],
            "entries":[["1","0"],["0","1"]]
        })
        .to_string(),
    )
    .unwrap();
}

#[test]
fn same_score_does_not_identify_a_column_selection_axis_or_noise_model() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    vector_files(root);
    let base = save(&mut server, root, "base", VECTOR);
    assert_eq!(base["measures"]["chi2"], "4", "{base}");
    for (name, source) in [
        ("other_row", VECTOR.replace("< keep", "> keep")),
        ("same_mask", VECTOR.replace("< keep", "<= keep")),
        ("column", VECTOR.replace("d[\"signal\"]", "d[\"repeat\"]")),
        ("precision", VECTOR.replace("cov = c", "precision = c")),
        (
            "other_threshold",
            VECTOR.replace("keep = 0.5", "keep = 0.4"),
        ),
    ] {
        let changed = save(&mut server, root, name, &source);
        assert_eq!(
            changed["disposition"]["outcome"]["record"]["value"], "4",
            "{name}: {changed}"
        );
        compare(&mut server, "base", name, "refused");
    }
    for method in ["gaussian_ldlt", "consistency_graph"] {
        let input = VECTOR.replace("gaussian_ldlt", method);
        let before = format!("before-{method}");
        let after = format!("after-{method}");
        save(&mut server, root, &before, &input);
        save(
            &mut server,
            root,
            &after,
            &input.replace("predict signal = 0", "predict signal = 4"),
        );
        let diff = compare(&mut server, &before, &after, "comparable");
        assert!(
            diff["scientific"]
                .as_array()
                .unwrap()
                .iter()
                .any(|change| change["path"]
                    == "/body/findings/score/disposition/outcome/record/prediction_sha256"),
            "{method}: {diff}"
        );
    }
    for role in ["epoch.redshift", "epoch.scale_factor"] {
        let input = format!(
            "role {role}\n{}",
            VECTOR.replace(
                "from \"rows.json\"",
                &format!("from \"rows.json\" coordinates (z: {role})")
            )
        );
        let f = save(&mut server, root, role, &input);
        assert_eq!(f["disposition"]["outcome"]["record"]["value"], "4", "{f}");
    }
    let diff = compare(
        &mut server,
        "epoch.redshift",
        "epoch.scale_factor",
        "refused",
    );
    assert_eq!(diff["comparison_refusals"][0]["reason"], "axis_mismatch");
    let file = root.join("rows.json");
    fs::write(
        &file,
        fs::read_to_string(&file).unwrap().replace("z=1", "z=3"),
    )
    .unwrap();
    let shifted = save(&mut server, root, "moved", VECTOR);
    assert_eq!(shifted["measures"]["chi2"], "4");
    compare(&mut server, "base", "moved", "refused");
    server.finish();
}

#[test]
fn every_covariance_block_and_empirical_operand_participates() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    vector_files(root);
    let joint = r#"
role signal : Dimensionless
artifact row_axes: Axes from "rows.json"
artifact c: Matrix from "c.json" axes row_axes
artifact second: Matrix from "second.json" axes row_axes
measurement left: Vector[row_axes, Dimensionless] { value 0 noise gaussian(cov = c) }
measurement right: Vector[row_axes, Dimensionless] { value 1 noise gaussian(cov = second) }
theory zero { predict signal = 0 }
compare score: left, right ~ zero accept chi2 <= 20 by gaussian_ldlt
"#;
    let matrix = |n: &str| {
        fs::write(
            root.join("second.json"),
            json!({
                "schema_version":"plumb.matrix/v1","id":"other","labels":["r1","r2"],
                "entries":[[n,"0"],["0",n]]
            })
            .to_string(),
        )
        .unwrap()
    };
    matrix("2");
    let a = save(&mut server, root, "a", joint);
    assert_eq!(a["measures"]["chi2"], "1", "{a}");
    matrix("4");
    let b = save(&mut server, root, "b", joint);
    assert_eq!(b["measures"]["chi2"], "1/2", "{b}");
    assert_ne!(
        a["disposition"]["outcome"]["record"]["covariance_sha256"],
        b["disposition"]["outcome"]["record"]["covariance_sha256"]
    );
    compare(&mut server, "a", "b", "refused");

    let pair = r#"
role reading : Dimensionless
measurement a: reading = 2 +- 1
measurement b: reading = 0 +- 1
def coupled = 0.5
correlated pair: a, b cov coupled
theory zero { predict reading = 0 }
compare score: a, b ~ zero accept chi2 <= 20 by gaussian_ldlt
"#;
    let pos = save(&mut server, root, "positive", pair);
    let neg = save(
        &mut server,
        root,
        "negative",
        &pair.replace("= 0.5", "= -0.5"),
    );
    for finding in [pos, neg] {
        assert_eq!(finding["measures"]["chi2"], "16/3", "{finding}");
    }
    compare(&mut server, "positive", "negative", "refused");

    let residual = pair.replace("a, b ~ zero", "a ~ b");
    let contrast = save(&mut server, root, "contrast", &residual);
    let rhs = save(
        &mut server,
        root,
        "rhs",
        &residual.replace("= 0 +- 1", "= 0 +- 2"),
    );
    assert_eq!(contrast["measures"]["chi2"], "4", "{contrast}");
    assert_eq!(rhs["measures"]["chi2"], "1", "{rhs}");
    compare(&mut server, "contrast", "rhs", "refused");
    server.finish();
}

#[test]
fn scalar_coordinates_and_model_parameters_can_both_be_supplied_by_at() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    let source = r#"
role epoch.redshift
role length(z: epoch.redshift): m
measurement reading: length = 2 +- 1 m
theory point {
    param scale in [-3, 3]
    predict length(z) = scale * z * 1 m
}
compare score: reading ~ point at z = 1, scale = 0 accept chi2 <= 20 by gaussian_ldlt
"#;
    for method in ["gaussian_ldlt", "consistency_graph"] {
        let source = source.replace("gaussian_ldlt", method);
        let at = format!("{method}-at");
        let moved = format!("{method}-moved");
        let candidate = format!("{method}-candidate");
        for (case, input, score) in [
            (&at, source.clone(), "4"),
            (&moved, source.replace("z = 1", "z = 2"), "4"),
            (&candidate, source.replace("scale = 0", "scale = 1"), "1"),
        ] {
            let f = save(&mut server, root, case, &input);
            assert_eq!(f["disposition"]["outcome"]["record"]["value"], score, "{f}");
        }
        compare(&mut server, &at, &moved, "refused");
        compare(&mut server, &at, &candidate, "comparable");
    }
    server.finish();
}

#[test]
fn cancellation_does_not_hide_the_measured_inputs_of_an_inference() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    let source = r#"
role distance : m
measurement near: distance = 3 +- 1 m
measurement far: distance = 5 +- 1 m
inference obs: distance { value far - near }
theory point { predict distance = 0 m }
compare score: obs ~ point accept chi2 <= 20 by gaussian_ldlt
"#;
    let shifted = source.replace("= 3", "= 4").replace("= 5", "= 6");
    for (name, input) in [("base", source), ("shifted", &shifted)] {
        let f = save(&mut server, root, name, input);
        assert_eq!(f["disposition"]["outcome"]["record"]["value"], "2", "{f}");
    }
    compare(&mut server, "base", "shifted", "refused");

    let published = r#"
role distance : m
measurement original: distance = 4 +- 1 m
inference obs: distance = 2 +- 1 m { derived from original }
theory fixed { predict distance = 0 m }
compare score: obs ~ fixed accept chi2 <= 20 by gaussian_ldlt
"#;
    let original = save(&mut server, root, "published", published);
    let revised = save(
        &mut server,
        root,
        "revised",
        &published.replace("= 4 +-", "= 5 +-"),
    );
    assert_eq!(original["measures"]["chi2"], "4");
    assert_eq!(original["measures"], revised["measures"]);
    assert_ne!(
        original["comparison_inputs"]["data_sha256"],
        revised["comparison_inputs"]["data_sha256"]
    );
    compare(&mut server, "published", "revised", "refused");

    let prediction = r#"
role distance : m
measurement obs: distance = 2 +- 1 m
def central = 0
prediction reference: distance = central +- 1 m { derived from benchmark.response_at_setting }
compare score: obs ~ reference accept chi2 <= 20 by gaussian_ldlt
"#;
    let changed = prediction.replace("central = 0", "central = 1");
    let a = save(&mut server, root, "prediction", prediction);
    let b = save(&mut server, root, "changed", &changed);
    assert_eq!(a["disposition"]["outcome"]["record"]["value"], "2", "{a}");
    assert_eq!(b["disposition"]["outcome"]["record"]["value"], "1/2", "{b}");
    compare(&mut server, "prediction", "changed", "comparable");
    let different_sigma = prediction.replace("central +- 1", "central +- 2");
    let noisy = save(&mut server, root, "noisy", &different_sigma);
    assert_eq!(
        noisy["disposition"]["outcome"]["record"]["value"], "4/5",
        "{noisy}"
    );
    compare(&mut server, "prediction", "noisy", "refused");
    server.finish();
}

#[test]
fn a_perfect_fit_does_not_erase_the_observed_data_or_noise() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    vector_files(root);
    fs::write(root.join("design.csv"), "1,1\n").unwrap();
    fs::write(
        root.join("params.json"),
        json!({
            "schema_version":"plumb.axis_manifest/v1","id":"params",
            "items":[{"id":"mean","role":"signal","unit":"1","coordinate":""}]
        })
        .to_string(),
    )
    .unwrap();
    let source = r#"
role signal : Dimensionless
artifact row_axes: Axes from "rows.json"
artifact params: Axes from "params.json"
artifact design: CSV layout matrix from "design.csv" axes params, row_axes
measurement obs: Vector[row_axes, Dimensionless] {
    value 2
    noise gaussian(sigma = 1)
}
fit score: obs ~ linear(design) as q accept chi2 <= 20 by validated_gls
"#;
    for (name, input) in [
        ("base", source.to_string()),
        ("data", source.replace("value 2", "value 3")),
        ("noise", source.replace("sigma = 1", "sigma = 2")),
    ] {
        let f = save(&mut server, root, name, &input);
        let record = &f["disposition"]["outcome"]["record"];
        assert_eq!(record["metric"], "chi2_min", "{f}");
        assert_eq!(record["value"], "0", "{f}");
        if name != "base" {
            compare(&mut server, "base", name, "refused");
        }
    }
    server.finish();
}

#[test]
fn emitted_views_preserve_their_signed_projection_and_input_identity_through_pins() {
    let tmp = tempdir().unwrap();
    let root = tmp.path();
    let mut server = Session::start(root, &root.join(".cache"));
    let axis = |file: &str, ids: &[&str]| {
        let items: Vec<_> = ids
            .iter()
            .map(|id| {
                json!({
                    "id": id, "role": "signal", "unit": "1", "coordinate": ""
                })
            })
            .collect();
        fs::write(
            root.join(file),
            json!({
                "schema_version": "plumb.axis_manifest/v1", "id": file, "items": items
            })
            .to_string(),
        )
        .unwrap();
    };
    axis("rows.json", &["a", "b"]);
    axis("params.json", &["left", "right"]);
    axis("later.json", &["later"]);
    axis("single.json", &["p"]);
    fs::write(root.join("design.csv"), "1,0\n0,1\n").unwrap();
    fs::write(root.join("later.csv"), "1\n").unwrap();
    let source = r#"
role signal
measurement a: signal = 2 +- 1
measurement b: signal = 2 +- 1
measurement later: signal = 2 +- 1
artifact grid: Axes from "rows.json"
artifact pars: Axes from "params.json"
artifact d: CSV layout matrix from "design.csv" axes pars, grid
artifact newdata: Axes from "later.json"
artifact single: Axes from "single.json"
artifact again: CSV layout matrix from "later.csv" axes single, newdata
fit reduced: a, b ~ linear(d) as q
  emit (valuefit: signal = q["left"], untouched: signal = q["right"])
  view chosen(valuefit)
  accept chi2 <= 90 by validated_gls
fit pinned: later ~ linear(again)
  pin p from reduced.chosen
  emit (result: signal = q["p"])
  by validated_gls
theory point { predict signal = 0 }
compare score: reduced.valuefit ~ point accept chi2 <= 90 by gaussian_ldlt
compare control: reduced.untouched ~ point accept chi2 <= 90 by gaussian_ldlt
compare chained: pinned.result ~ point accept chi2 <= 90 by gaussian_ldlt
"#;
    let base = save_body(&mut server, root, "base", source);
    let status = |server: &mut Session, before: &str, after: &str, refused: &[&str]| {
        let verdict = server.call(1, "compare", json!({"left": before, "right": after}));
        let checks = verdict["result"].as_array().unwrap();
        let failures: Vec<_> = checks
            .iter()
            .filter(|check| {
                let name = check["obligation_id"].as_str().unwrap();
                let reject = refused.contains(&name);
                assert_eq!(
                    check["status"],
                    if reject { "refused" } else { "comparable" },
                    "{after}: {checks:?}"
                );
                reject
            })
            .collect();
        assert_eq!(refused.len(), failures.len());
        let diff = server.call(2, "diff", json!({"old": before, "new": after}));
        assert_eq!(diff["result"]["comparison_refusals"], json!(failures));
    };
    let axis = "reduced.valuefit";
    let original = &base["emitted"][axis];
    assert_eq!(
        base["findings"]["score"]["measures"]["chi2"],
        json!({"lo":"4","hi":"4"})
    );
    for (name, expression, changed) in [
        ("other", r#"q["right"]"#, true),
        ("signed", r#"4 - q["left"]"#, true),
        ("zero", r#"q["left"] + 0*q["right"]"#, false),
        ("cancelled", r#"q["left"] + q["right"] - q["right"]"#, false),
    ] {
        let body = save_body(
            &mut server,
            root,
            name,
            &source.replace(r#"q["left"]"#, expression),
        );
        let factor = &body["emitted"][axis];
        for field in ["mean", "cov_stat", "identity"] {
            assert_eq!(original[field], factor[field], "{name}");
        }
        assert_eq!(
            original["inputs"]["emission.sha256"] != factor["inputs"]["emission.sha256"],
            changed
        );
        let refused: &[&str] = if changed {
            &["score", "pinned", "chained"]
        } else {
            &[]
        };
        status(&mut server, "base", name, refused);
    }

    fs::write(root.join("design.csv"), "1,1\n").unwrap();
    let common = source
        .replace("axes pars, grid", "axes single, grid")
        .replace(r#"q["left"]"#, r#"q["p"]"#)
        .replace(r#"q["right"]"#, r#"q["p"]"#)
        .replace("a: signal = 2", "a: signal = levels.low")
        .replace("b: signal = 2", "b: signal = levels.high");
    let pair = |lo, hi| format!("theory levels {{ def low = {lo} def high = {hi} }}\n{common}");
    let left = save_body(&mut server, root, "ordered", &pair(2, 3));
    let right = save_body(&mut server, root, "swapped", &pair(3, 2));
    assert_eq!(
        left["emitted"][axis]["mean"],
        right["emitted"][axis]["mean"]
    );
    assert_ne!(
        left["emitted"][axis]["inputs"]["comparison_inputs.sha256"],
        right["emitted"][axis]["inputs"]["comparison_inputs.sha256"]
    );
    status(
        &mut server,
        "ordered",
        "swapped",
        &["reduced", "score", "control", "pinned", "chained"],
    );
    fs::write(root.join("design.csv"), "1,0\n0,1\n").unwrap();
    fs::write(
        root.join("lab.plumb"),
        source.split_once("fit pinned:").unwrap().0,
    )
    .unwrap();
    let imported = |imports, fit, role| {
        format!(
            "import lab ({imports})\n\
            theory point {{ predict {role} = 0 }}\n\
            compare scalar: {fit}.valuefit ~ point accept chi2 <= 90 by gaussian_ldlt\n\
            compare vector: {fit}.chosen ~ point accept chi2 <= 90 by gaussian_ldlt\n"
        )
    };
    let direct = save_body(
        &mut server,
        root,
        "direct",
        &imported("reduced, signal", "reduced", "signal"),
    );
    let aliased = save_body(
        &mut server,
        root,
        "aliased",
        &imported("reduced as other, signal as r", "other", "r"),
    );
    for check in ["scalar", "vector"] {
        assert_eq!(
            direct["findings"][check]["comparison_inputs"],
            aliased["findings"][check]["comparison_inputs"]
        );
    }
    status(&mut server, "direct", "aliased", &[]);
    server.finish();
}
