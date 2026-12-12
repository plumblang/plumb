use super::{Session, cli};
use serde_json::{Value, json};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::process::Command;
use tempfile::{TempDir, tempdir};

fn workspace(source: &str) -> TempDir {
    let dir = tempdir().unwrap();
    fs::write(dir.path().join("input.plumb"), source).unwrap();
    dir
}

fn inspect(root: &Path, args: &[&str]) -> Value {
    let result = cli(root, &root.join("cache"), args);
    assert!(
        result["graph"].is_object(),
        "{args:?} {}",
        result["message"]
    );
    let ids = nodes(&result)
        .iter()
        .map(|n| n["id"].as_str().unwrap())
        .collect::<Vec<_>>();
    assert!(ids.is_sorted());
    let ids = ids.into_iter().collect::<BTreeSet<_>>();
    assert_eq!(ids.len(), nodes(&result).len());
    for edge in result["graph"]["edges"].as_array().unwrap() {
        for end in ["from", "to"] {
            assert!(ids.contains(edge[end].as_str().unwrap()), "{edge}");
        }
    }
    if result.get("impact").is_none() {
        for node in nodes(&result) {
            for reference in ["role", "axes"] {
                if let Some(id) = node["quantity"][reference].as_str() {
                    assert!(ids.contains(id), "missing {id} from {}", node["id"]);
                }
            }
        }
        for t in result["theories"].as_array().unwrap() {
            for member in ["parameters", "predictions", "definitions"] {
                for record in t[member].as_array().unwrap() {
                    for key in ["node", "declared_by", "mixin", "overrides"] {
                        if let Some(id) = record[key].as_str() {
                            assert!(ids.contains(id), "missing {key} {id} from {record}");
                        }
                    }
                }
            }
        }
    }
    result
}

fn nodes(result: &Value) -> &[Value] {
    result["graph"]["nodes"].as_array().unwrap()
}

fn node<'a>(result: &'a Value, id: &str) -> &'a Value {
    nodes(result)
        .iter()
        .find(|n| n["id"] == id)
        .unwrap_or_else(|| panic!("missing {id}"))
}

fn edge(result: &Value, from: &str, kind: &str, to: &str) {
    assert!(
        result["graph"]["edges"]
            .as_array()
            .unwrap()
            .iter()
            .any(|e| e["from"] == from && e["kind"] == kind && e["to"] == to),
        "missing {from} -> {kind} -> {to}"
    );
}

fn impact(root: &Path, symbol: &str) -> Value {
    inspect(root, &["impact", "input.plumb", "--symbol", symbol])
}

const TREE: &str = r#"role lab.signal: m
def base = 1 m
def unrelated = 10 s
measurement hit: lab.signal = 2 +- 1 m
theory A {
  param amplitude in [1, 3] m
  def other = 10 m
  def shift = base
  def centre = shift + amplitude
  predict lab.signal = centre
}
theory B extends A {
  override param amplitude in [2, 3] m
  override def shift = 5 m
}
compare a_run: hit ~ A at amplitude = 1 m accept chi2 <= 9 by gaussian_ldlt
compare b_run: hit ~ B at amplitude = 3 m accept chi2 <= 9 by gaussian_ldlt
"#;

#[test]
fn terminal_reports_show_origin_and_distinguish_current_findings_from_edits() {
    let tmp = workspace(TREE);
    let report = |args: &[&str]| {
        let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .args(args)
            .current_dir(tmp.path())
            .env("PLUMB_CACHE_DIR", tmp.path().join("cache"))
            .env("PLUMB_OFFLINE", "1")
            .output()
            .unwrap();
        assert!(output.status.success());
        String::from_utf8(output.stdout).unwrap()
    };
    let expand = report(&["expand", "input.plumb", "--theory", "B"]);
    for text in [
        "theory B extends A",
        "in [2 m, 3 m]",
        "overrides A.shift",
        "inherited from A",
        "input.plumb:9:7",
        "noise gaussian(sigma = 1 m)",
        "current conflict",
    ] {
        assert!(expand.contains(text), "{text} missing from {expand}");
    }
    let trace = report(&["impact", "input.plumb", "--symbol", "base"]);
    assert!(trace.contains("No change has been evaluated"));
    assert!(trace.contains("1 dependent obligation, 1 evaluated"));
    assert!(trace.contains("compare a_run"));
    assert!(!trace.contains("compare b_run"));
}

#[test]
fn inheritance_rebinds_reads_and_preserves_definition_sites() {
    let tmp = workspace(TREE);
    let root = tmp.path();
    let result = inspect(root, &["expand", "input.plumb", "--theory", "B"]);
    let theories = result["theories"].as_array().unwrap();
    assert_eq!(theories.len(), 1);
    let b = &theories[0];
    assert_eq!(b["extends"], "<entry>::A");
    assert_eq!(b["parameters"][0]["status"], "overridden");
    assert_eq!(
        b["parameters"][0]["overrides"],
        "<entry>::A/member/amplitude"
    );
    assert_eq!(b["predictions"][0]["status"], "inherited");
    assert_eq!(b["definitions"][0]["declared_by"], "<entry>::A");
    let centre = node(&result, "<entry>::B/member/centre");
    assert_eq!(centre["location"]["line"], 9);
    assert_eq!(centre["quantity"]["source"], "shift + amplitude");
    assert!(centre["quantity"].get("coherent_value").is_none());
    assert_eq!(
        node(&result, "<entry>::B/member/amplitude")["domain"],
        json!({"lo":"2 m","hi":"3 m"})
    );
    assert_eq!(
        node(&result, "<entry>::B/member/shift")["quantity"]["coherent_value"]["coefficient"],
        "5"
    );
    edge(
        &result,
        "<entry>::B/member/centre",
        "reads",
        "<entry>::B/member/shift",
    );
    let base = impact(root, "base");
    assert_eq!(base["impact"]["obligations"], json!(["<entry>::a_run"]));
    assert_eq!(base["impact"]["change_evaluated"], false);
    assert_eq!(
        impact(root, "A")["impact"]["obligations"],
        json!(["<entry>::a_run", "<entry>::b_run"])
    );
    assert_eq!(
        impact(root, "A.centre")["impact"]["obligations"],
        json!(["<entry>::a_run", "<entry>::b_run"])
    );
    assert_eq!(impact(root, "unrelated")["impact"]["possible"], json!([]));
    assert_eq!(impact(root, "A.other")["impact"]["obligations"], json!([]));
    assert_eq!(
        impact(root, "B.shift")["impact"]["currently_evaluated"],
        json!(["<entry>::b_run"])
    );
}

#[test]
fn conditional_input_preserves_pass_conflict_and_refusal() {
    let tmp = workspace(
        r#"
role lab.signal: Dimensionless
assumption stat.hold: statistical "Hold this calibration at its centre."
def central = 4
measurement reference: lab.signal = central +- 10
def nominal = central fixed from reference assuming stat.hold
measurement near: lab.signal = 5 +- 1
measurement far: lab.signal = 8 +- 1
theory point { predict lab.signal = nominal }
compare pass: near ~ point accept chi2 <= 9 by gaussian_ldlt
compare fail: far ~ point accept chi2 <= 9 by gaussian_ldlt
compare calibration: reference ~ point accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    let result = inspect(tmp.path(), &["expand", "input.plumb"]);
    assert_eq!(
        result["theories"][0]["premises"],
        json!(["<entry>::stat.hold"])
    );
    assert_eq!(
        node(&result, "<entry>::nominal")["fixed"]["source"],
        "<entry>::reference"
    );
    let reference = node(&result, "<entry>::reference");
    assert_eq!(reference["quantity"]["role"], "<entry>::lab.signal");
    assert_eq!(reference["stages"][1]["family"], "gaussian");
    assert_eq!(
        reference["stages"][1]["arguments"][0]["quantity"]["coherent_value"]["coefficient"],
        "10"
    );
    let result = impact(tmp.path(), "stat.hold");
    let summary = &result["impact"];
    assert_eq!(summary["obligations"].as_array().unwrap().len(), 3);
    assert_eq!(
        summary["currently_evaluated"],
        json!(["<entry>::fail", "<entry>::pass"])
    );
    assert_eq!(
        node(&result, "<entry>::pass")["finding"]["measures"]["chi2"],
        "1"
    );
    assert_eq!(
        node(&result, "<entry>::fail")["finding"]["disposition"]["outcome"]["outcome"],
        "conflict"
    );
    assert_eq!(
        node(&result, "<entry>::calibration")["finding"]["disposition"]["reason"],
        "circular_calibration"
    );
}

#[test]
fn imported_alias_and_origin_have_one_reverse_graph() {
    let tmp = workspace(
        r#"import std.gravity (cassini_offset as centre)
def adjusted = centre * 2
theory trial {
  def half = adjusted / 2
  predict gravity.ppn_gamma_minus_one = half assuming regime.ppn_metric
}
audit trial against std.gravity.cassini
"#,
    );
    let result = inspect(tmp.path(), &["expand", "input.plumb"]);
    let id = "std.gravity::cassini_offset";
    let offset = node(&result, id);
    assert_eq!(offset["location"]["file"], "std/gravity.plumb");
    assert!(
        offset["aliases"]
            .as_array()
            .unwrap()
            .contains(&json!("centre"))
    );
    edge(&result, "<entry>::adjusted", "reads", id);
    edge(&result, "module:input", "imports", id);
    let alias = impact(tmp.path(), "centre");
    assert!(alias == impact(tmp.path(), "std.gravity.cassini_offset"));
    assert!(alias == impact(tmp.path(), id));
    assert_eq!(alias["impact"]["symbol"], id);
    let actual = "std.gravity::std.gravity.cassini/block/cassini";
    edge(&alias, "audit:audit", "checks", actual);
    assert_eq!(
        node(&alias, actual)["finding"]["disposition"]["reason"],
        "circular_calibration"
    );
}

#[test]
fn cli_and_service_match_including_diagnostics_and_live_edits() {
    let tmp = workspace(TREE);
    let root = tmp.path();
    let cache = root.join("cache");
    let mut session = Session::start(root, &cache);
    for (i, (method, key, name, valid)) in [
        ("expand", "theory", "B", true),
        ("impact", "symbol", "base", true),
        ("impact", "symbol", "missing", false),
        ("impact", "symbol", "shift", false),
        ("expand", "theory", "missing", false),
    ]
    .into_iter()
    .enumerate()
    {
        let response = session.call(
            i as u64,
            method,
            json!({"target":"input.plumb",key:name,"offline":true}),
        );
        assert_eq!(
            response["exit_code"],
            if valid { 0 } else { 2 },
            "{method} {name}"
        );
        let single = cli(
            root,
            &cache,
            &[
                method,
                "input.plumb",
                &format!("--{key}"),
                name,
                "--offline",
            ],
        );
        assert!(
            response["result"] == single,
            "CLI/serve mismatch for {method} {name}"
        );
        if !valid {
            let expected = if name == "shift" {
                "ambiguous symbol"
            } else {
                "unknown"
            };
            assert!(single["message"].as_str().unwrap().contains(expected));
        }
    }
    for (method, params) in [
        ("impact", json!({"target":"input.plumb"})),
        ("expand", json!({"target":"input.plumb","symbol":"base"})),
        (
            "impact",
            json!({"target":"input.plumb","symbol":"base","class":"untrusted"}),
        ),
    ] {
        let response = session.call(6, method, params);
        assert_eq!(response["error"]["code"], "invalid_params");
    }
    fs::write(root.join("input.plumb"), "def broken = )").unwrap();
    let error = session.call(7, "expand", json!({"target":"input.plumb"}));
    assert_eq!(error["exit_code"], 2);
    assert_eq!(
        error["result"],
        cli(root, &cache, &["expand", "input.plumb"])
    );
    assert_eq!(error["result"]["diagnostics"][0]["line"], 1);
    fs::write(
        root.join("input.plumb"),
        TREE.replace("def shift = base", "def shift = 0 m"),
    )
    .unwrap();
    let edited = session.call(8, "impact", json!({"target":"input.plumb","symbol":"base"}));
    assert_eq!(edited["result"]["impact"]["possible"], json!([]));
    session.finish();
}

#[test]
fn warm_inspections_recheck_locations_imports_and_proof_files() {
    let text = r#"import source (calibration as origin)
def adjusted = origin * 2
claim sidecar: 1 == 1 by lean "sidecar.lean"
"#;
    let tmp = workspace(text);
    let root = tmp.path();
    let cache = root.join("cache");
    fs::write(root.join("copy.plumb"), text).unwrap();
    fs::write(root.join("source.plumb"), "def calibration = 1").unwrap();
    fs::write(root.join("sidecar.lean"), "first").unwrap();
    let mut session = Session::start(root, &cache);
    for (i, path) in ["input.plumb", "copy.plumb"].into_iter().enumerate() {
        let response = session.call(i as u64, "expand", json!({"target":path}));
        assert_eq!(response["exit_code"], 0);
        let adjusted = node(&response["result"], "<entry>::adjusted");
        assert_eq!(adjusted["location"]["file"], path);
        assert_eq!(adjusted["quantity"]["coherent_value"]["coefficient"], "2");
    }
    let locked = session.call(3, "expand", json!({"target":"copy.plumb","locked":true}));
    assert_ne!(
        locked["exit_code"], 0,
        "a warm entry must not bypass lock verification"
    );
    fs::write(root.join("source.plumb"), "def calibration = 3").unwrap();
    let edited = session.call(
        4,
        "impact",
        json!({"target":"copy.plumb","symbol":"origin"}),
    );
    let adjusted = node(&edited["result"], "<entry>::adjusted");
    assert_eq!(adjusted["quantity"]["coherent_value"]["coefficient"], "6");
    fs::write(root.join("sidecar.lean"), "other").unwrap();
    let after_proof = session.call(5, "expand", json!({"target":"copy.plumb"}));
    assert_eq!(
        node(&after_proof["result"], "data:sidecar.lean")["sha256"],
        plumb::syntax::elab::sha256_hex(b"other")
    );
    let fresh = session.call(6, "expand", json!({"target":"copy.plumb","no_cache":true}));
    assert!(fresh.get("modules").is_none());
    assert!(fresh["result"] == after_proof["result"]);
    assert_eq!(session.call(7, "invalidate", json!({}))["exit_code"], 0);
    let reset = session.call(8, "expand", json!({"target":"copy.plumb"}));
    assert!(reset["result"] == fresh["result"]);
    session.finish();
}

#[test]
fn fit_data_axes_and_emitted_factors_are_navigable() {
    let tmp = workspace(
        r#"
role phot.magnitude: mag
artifact rows_axis: Axes from "rows.json"
artifact parameters: Axes from "params.json"
artifact design: CSV layout matrix from "design.csv" axes parameters, rows_axis
measurement magnitudes: Vector[rows_axis, mag] { value 1 mag noise gaussian(sigma = 1 mag) }
fit ladder: magnitudes ~ linear(design) as q
  emit (M_B: phot.magnitude = q["M_B"], flow: phot.magnitude = q["M_B"] - q["scale"])
  view summary(M_B, flow)
  accept chi2 <= 2
  by validated_gls
"#,
    );
    let root = tmp.path();
    for (file, ids) in [
        ("rows.json", &["a", "b", "c"][..]),
        ("params.json", &["M_B", "scale"][..]),
    ] {
        let items: Vec<_> = ids
            .iter()
            .enumerate()
            .map(|(i, id)| {
                let location = if file == "rows.json" {
                    format!("z={i}")
                } else {
                    String::new()
                };
                json!({
                    "id":id,"role":"phot.magnitude","unit":"mag","coordinate":location
                })
            })
            .collect();
        let data = json!({"schema_version":"plumb.axis_manifest/v1","id":"manifest","items":items});
        fs::write(root.join(file), data.to_string()).unwrap();
    }
    fs::write(root.join("design.csv"), "1,1,1\n0,1,2\n").unwrap();
    let result = inspect(root, &["expand", "input.plumb"]);
    let file = node(&result, "data:design.csv");
    assert_eq!(file["sha256"].as_str().unwrap().len(), 64);
    assert_eq!(
        node(&result, "<entry>::design")["dataset_sha256"],
        file["sha256"]
    );
    let rows = node(&result, "<entry>::rows_axis");
    assert_eq!(rows["coordinates"][1]["components"][0]["name"], "z");
    assert_eq!(
        rows["coordinates"][1]["components"][0]["coherent_value"]["coefficient"],
        "1"
    );
    assert_eq!(
        node(&result, "<entry>::ladder/axes")["coordinates"][0]["id"],
        "M_B"
    );
    let summary = node(&result, "<entry>::ladder/output/summary");
    assert_eq!(summary["factor"]["mean"][0], json!({"lo":"1","hi":"1"}));
    assert!(summary["factor"]["cov_stat"].is_array());
    assert_eq!(summary["quantity"]["unit"], "mag");
    let result = impact(root, "design.csv");
    edge(&result, "<entry>::design", "data", "data:design.csv");
    edge(&result, "<entry>::ladder", "design", "<entry>::design");
    edge(
        &result,
        "<entry>::ladder/output/flow",
        "emitted_by",
        "<entry>::ladder",
    );
    assert_eq!(
        result["impact"]["currently_evaluated"],
        json!(["<entry>::ladder"])
    );
    let mut session = Session::start(root, &root.join("cache"));
    let request = json!({"target":"input.plumb","symbol":"design.csv"});
    let first = session.call(1, "impact", request.clone());
    assert!(first["result"] == result);
    fs::write(root.join("design.csv"), "1,1,1\n0,1,3\n").unwrap();
    let revised = session.call(2, "impact", request);
    assert!(revised["result"] == impact(root, "design.csv"));
    let revised_summary = node(&revised["result"], "<entry>::ladder/output/summary");
    assert_ne!(
        summary["factor"]["cov_stat"],
        revised_summary["factor"]["cov_stat"]
    );
    session.finish();

    // The global intercept and slope cannot be reinterpreted as measurements
    // at two different redshifts while keeping the same scalar projection.
    let params = root.join("params.json");
    let mut manifest: Value = serde_json::from_slice(&fs::read(&params).unwrap()).unwrap();
    manifest["items"][0]["coordinate"] = json!("z=0");
    manifest["items"][1]["coordinate"] = json!("z=1");
    fs::write(params, manifest.to_string()).unwrap();
    let refused = cli(root, &root.join("cache"), &["expand", "input.plumb"]);
    assert!(
        refused["message"].as_str().unwrap().contains("P0302"),
        "{refused}"
    );
    assert!(refused.get("graph").is_none());
}

#[test]
fn table_uses_distinguish_column_reads_from_row_counts() {
    let tmp = workspace(
        r#"
def constant = 1
def unrelated = 10
table data_points(x, y)
 | left => constant, unrelated
 | right => 2, unrelated
claim sum_x: sum(row in data_points, row["x"]) == 3 by exact_rational
claim two_rows: len(data_points) == 2 by exact_rational
"#,
    );
    let root = tmp.path();
    let result = inspect(root, &["expand", "input.plumb"]);
    edge(
        &result,
        "<entry>::two_rows",
        "reads",
        "<entry>::data_points",
    );
    edge(
        &result,
        "<entry>::sum_x",
        "reads",
        "<entry>::data_points/column/x",
    );
    assert_eq!(
        impact(root, "constant")["impact"]["obligations"],
        json!(["<entry>::sum_x"])
    );
    assert_eq!(
        impact(root, "unrelated")["impact"]["obligations"],
        json!([])
    );
    assert_eq!(
        impact(root, "data_points.y")["impact"]["possible"],
        json!([])
    );
}

#[test]
fn named_audits_keep_fixes_and_current_results_separate() {
    let tmp = workspace(
        r#"
theory light_time {
  param offset in [-1, 1]
  predict gravity.ppn_gamma_minus_one = offset assuming regime.ppn_metric
}
audit null: light_time against std.gravity.cassini { fix offset = 0 }
audit excluded: light_time against std.gravity.cassini { fix offset = 1e-4 }
audit varying: light_time against std.gravity.cassini { free offset }
"#,
    );
    let result = inspect(tmp.path(), &["expand", "input.plumb"]);
    assert_eq!(node(&result, "audit:excluded")["fixed"]["offset"], "1e-4");
    assert_eq!(node(&result, "audit:varying")["free"], json!(["offset"]));
    for (case, outcome) in [
        ("null", "compared"),
        ("excluded", "conflict"),
        ("varying", "compared"),
    ] {
        let id = format!("std.gravity::std.gravity.cassini/block/cassini/case/{case}");
        edge(&result, &format!("audit:{case}"), "checks", &id);
        assert_eq!(
            node(&result, &id)["finding"]["disposition"]["outcome"]["outcome"],
            outcome
        );
    }
}

#[test]
fn external_proof_is_an_input_and_is_never_run() {
    let tmp = workspace(
        r#"claim proof: 1 == 1 by lean "sidecar.lean"
claim disproof: 1 == 2 by lean refute theorem Demo.impossible from lake "formal" module Demo
"#,
    );
    let root = tmp.path();
    fs::write(root.join("sidecar.lean"), "unverified proof text").unwrap();
    fs::create_dir(root.join("formal")).unwrap();
    fs::write(root.join("formal/lakefile.toml"), r#"name = "formal""#).unwrap();
    fs::write(root.join("formal/Demo.lean"), "unverified theorem").unwrap();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        for tool in ["lean", "lake"] {
            let path = root.join(tool);
            fs::write(&path, "#!/bin/sh\necho invoked > invoked\nexit 1\n").unwrap();
            fs::set_permissions(path, fs::Permissions::from_mode(0o755)).unwrap();
        }
    }
    let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
        .args(["expand", "input.plumb", "--json"])
        .current_dir(root)
        .env("PATH", root)
        .env("PLUMB_CACHE_DIR", root.join("cache"))
        .output()
        .unwrap();
    assert!(output.status.success());
    assert!(!root.join("invoked").exists());
    let result: Value = serde_json::from_slice(&output.stdout).unwrap();
    edge(&result, "<entry>::proof", "evidence", "data:sidecar.lean");
    let project = "project:formal";
    let source = "data:formal/Demo.lean";
    edge(&result, "<entry>::disproof", "evidence", project);
    edge(&result, project, "evidence", source);
    assert_eq!(node(&result, source)["sha256"].as_str().unwrap().len(), 64);
    assert_eq!(
        node(&result, "<entry>::disproof")["external"],
        json!({"kind":"lake","project":project,"module":"Demo","theorem":"Demo.impossible","refute":true})
    );
    let disposition = &node(&result, "<entry>::proof")["finding"]["disposition"];
    assert_eq!(disposition["disposition"], "blocked");
    assert_eq!(disposition["reason"], "backend_unavailable");
}

#[test]
fn resolved_rule_chain_keeps_premises_distinct_from_statistical_noise() {
    let tmp = workspace(
        r#"
role lab.raw: Dimensionless
role lab.mid: Dimensionless
role lab.final: Dimensionless
assumption calibration.read: calibration "Detector scale."
assumptions readings = calibration.read
assumption regime.safe: regime "Readout within calibrated range."
bounded drift: abs(delta) <= 0.1 assuming calibration.read
inference obs: lab.final = 0 +- 1 {
   shared drift along 1
   conditioned on detector_response requires regime.safe
}
rule first: (lab.raw) -> lab.mid grants regime.safe = 2 * raw
rule second: (lab.mid) -> lab.final = 2 * mid
mixin base_signal {
   def signal = 2
   predict lab.raw = signal assuming readings
}
theory detector {
   include base_signal
}
compare check_detector: obs ~ detector accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    let result = inspect(tmp.path(), &["expand", "input.plumb"]);
    let prediction = &result["theories"][0]["predictions"][0];
    assert_eq!(prediction["mixin"], "<entry>::base_signal");
    let arm = prediction["node"].as_str().unwrap();
    edge(&result, arm, "includes", "<entry>::readings");
    edge(
        &result,
        "<entry>::readings",
        "contains",
        "<entry>::calibration.read",
    );
    let first = "<entry>::detector/via/<entry>::first/arm/<entry>::lab.mid";
    let last = "<entry>::detector/via/<entry>::second/arm/<entry>::lab.final";
    edge(&result, first, "reads", arm);
    edge(&result, last, "reads", first);
    edge(&result, "<entry>::check_detector", "reduces", last);
    edge(
        &result,
        "<entry>::obs",
        "conditioning",
        "<entry>::regime.safe",
    );
    edge(&result, "<entry>::obs", "shared", "<entry>::drift");
    assert_eq!(
        node(&result, "<entry>::drift")["bound"],
        "abs(delta) <= 0.1"
    );
    assert_eq!(
        node(&result, "<entry>::obs")["stages"][1]["model"],
        "gaussian(sigma = 1)"
    );
    for symbol in [
        "readings",
        "detector.signal",
        "first",
        "drift",
        "regime.safe",
    ] {
        assert_eq!(
            impact(tmp.path(), symbol)["impact"]["obligations"],
            json!(["<entry>::check_detector"]),
            "{symbol}"
        );
    }
}

#[test]
fn nested_bundle_does_not_restore_a_withdrawn_premise() {
    let tmp = workspace(
        r#"
assumption sci.p: regime
assumption sci.q: regime
assumptions both = sci.p, sci.q
assumptions group = both
role demo.signal: Dimensionless
theory A {
    assume group
    predict demo.signal = 1 assuming group
}
theory B extends A { relax sci.q }
measurement obs: demo.signal = 1 +- 1
compare checka: obs ~ A accept chi2 <= 9 by gaussian_ldlt
compare checkb: obs ~ B accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    let result = inspect(tmp.path(), &["expand", "input.plumb", "--theory", "B"]);
    assert_eq!(result["theories"][0]["premises"], json!(["<entry>::sci.p"]));
    edge(&result, "<entry>::B", "relaxes", "<entry>::sci.q");
    edge(&result, "<entry>::group", "includes", "<entry>::both");
    assert_eq!(
        impact(tmp.path(), "sci.q")["impact"]["obligations"],
        json!(["<entry>::checka"])
    );
    for symbol in ["sci.p", "both", "group"] {
        assert_eq!(
            impact(tmp.path(), symbol)["impact"]["obligations"],
            json!(["<entry>::checka", "<entry>::checkb"])
        );
    }
}

#[test]
fn condition_application_and_specialized_calls_retain_their_source() {
    let tmp = workspace(
        r#"
def sq(x) = x^2
def apply(f: Function[Dimensionless,Dimensionless], x: Dimensionless) = f(x)
theory model {
    def signal(x) = apply(sq, x)
    def unused(x) = x
}
condition positive(T: Theory) = forall x in [0, 1], T.signal(x) >= 0
claim proof: model supports positive by exact_symbolic
"#,
    );
    let result = inspect(tmp.path(), &["expand", "input.plumb"]);
    edge(
        &result,
        "<entry>::proof",
        "conditioning",
        "<entry>::positive",
    );
    edge(
        &result,
        "<entry>::proof",
        "reads",
        "<entry>::model/member/signal",
    );
    for symbol in ["sq", "apply", "model.signal", "positive"] {
        assert_eq!(
            impact(tmp.path(), symbol)["impact"]["obligations"],
            json!(["<entry>::proof"]),
            "{symbol}"
        );
    }
    assert_eq!(
        impact(tmp.path(), "model.unused")["impact"]["possible"],
        json!([])
    );
}

#[test]
fn discharged_premise_points_to_the_checked_certificate() {
    let tmp = workspace(
        r#"
assumption math.identity: mathematical "Unit identity." states 1 == 1
claim identity discharges math.identity by exact_rational
claim use: 1 == 1 assuming math.identity by exact_rational
"#,
    );
    let result = impact(tmp.path(), "identity");
    edge(
        &result,
        "<entry>::math.identity",
        "discharge",
        "<entry>::identity",
    );
    let premise = impact(tmp.path(), "math.identity");
    edge(
        &premise,
        "<entry>::identity",
        "discharge_target",
        "<entry>::math.identity",
    );
    assert_eq!(
        premise["impact"]["obligations"],
        json!(["<entry>::identity", "<entry>::use"])
    );
    assert_eq!(
        node(&premise, "<entry>::identity")["discharges"],
        json!(["<entry>::math.identity"])
    );
    edge(&result, "<entry>::use", "evidence", "<entry>::identity");
    assert_eq!(
        node(&result, "<entry>::use")["finding"]["assumptions"]["assumptions"]["math.identity"]["discharged_by"]
            ["checker"],
        "exact_rational"
    );
}

#[test]
fn gravitational_wave_example_resolves_prediction_replacements_and_assumptions() {
    let tmp = workspace(include_str!("../../../examples/gravity/tensor_speed.plumb"));
    let root = tmp.path();
    let result = inspect(
        root,
        &["expand", "input.plumb", "--theory", "faster_tensor"],
    );
    let theory = &result["theories"][0];
    let predictions = theory["predictions"].as_array().unwrap();
    let speed = predictions
        .iter()
        .find(|p| p["name"] == "gravity.tensor_speed_excess")
        .unwrap();
    assert_eq!(speed["status"], "overridden");
    assert_eq!(
        predictions
            .iter()
            .filter(|p| p["status"] == "inherited")
            .count(),
        2
    );
    let n = node(&result, speed["node"].as_str().unwrap());
    assert_eq!(
        n["quantity"]["coherent_value"]["coefficient"],
        "1/500000000000000"
    );
    assert_eq!(n["grants"].as_array().unwrap().len(), 1);
    let run = impact(root, "faster_tensor.alpha_T");
    assert_eq!(run["impact"]["obligations"], json!([]));
    let run = impact(root, "luminal_tensor.alpha_T");
    assert!(
        run["impact"]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|id| id.as_str().unwrap().ends_with("/block/arrival_lag"))
    );
    let expanded = inspect(root, &["expand", "input.plumb"]);
    let ids = nodes(&expanded)
        .iter()
        .map(|n| n["id"].as_str().unwrap())
        .collect::<BTreeSet<_>>();
    for n in nodes(&impact(root, "unit:s")) {
        assert!(
            ids.contains(n["id"].as_str().unwrap()),
            "unused implicit symbol {}",
            n["id"]
        );
    }
}

#[test]
fn missing_solver_evidence_preserves_structure_and_never_yields_a_verdict() {
    let tmp = workspace(
        r#"role probe.angle: Dimensionless
measurement angle: probe.angle = 0.01041 +- 0.000001
theory proposal {
  param h in [0.674, 0.674]
  param theta: Dimensionless from class.theta_star(h, 0.02223208, 0.11984693, 2.0328, 1.08, 0.0000001)
  predict probe.angle = theta
}
compare protocol: angle ~ proposal accept chi2 <= 9 by gaussian_ldlt
"#,
    );
    let root = tmp.path();
    let result = inspect(root, &["expand", "input.plumb"]);
    assert_eq!(result["missing_backend_evidence"][0]["location"]["line"], 5);
    assert!(
        node(&result, "<entry>::proposal/member/theta")["backend"]
            .as_str()
            .unwrap()
            .starts_with("class.theta_star(")
    );
    edge(
        &result,
        "<entry>::proposal/member/theta",
        "evidence",
        "<entry>::proposal/member/h",
    );
    let result = impact(root, "proposal.h");
    assert_eq!(
        result["impact"]["obligations"],
        json!(["<entry>::protocol"])
    );
    assert_eq!(result["impact"]["currently_evaluated"], json!([]));
    assert!(node(&result, "<entry>::protocol").get("finding").is_none());
    let check = cli(root, &root.join("cache"), &["check", "input.plumb"]);
    assert_eq!(check["exit_code"], 2);
    assert!(
        check["message"]
            .as_str()
            .unwrap()
            .contains("requires pinned backend evidence")
    );
}

#[test]
fn witness_pin_is_checked_before_tracing_its_audit() {
    let data = br#"{"offset":"0"}"#;
    let sha = plumb::syntax::elab::sha256_hex(data);
    let tmp = workspace(&format!(
        r#"
theory light_time {{
  param offset in [-1, 1]
  predict gravity.ppn_gamma_minus_one = offset assuming regime.ppn_metric
}}
audit suggested: light_time against std.gravity.cassini {{
  witness from "seed.json" sha256 "{sha}"
}}
"#
    ));
    let root = tmp.path();
    fs::write(root.join("seed.json"), data).unwrap();
    let result = impact(root, "seed.json");
    let block = "std.gravity::std.gravity.cassini/block/cassini/case/suggested";
    assert_eq!(node(&result, "data:seed.json")["sha256"], sha);
    edge(&result, block, "witness", "data:seed.json");
    edge(&result, "audit:suggested", "checks", block);
    let mut session = Session::start(root, &root.join("cache"));
    let warm = session.call(1, "expand", json!({"target":"input.plumb"}));
    assert_eq!(warm["exit_code"], 0);
    fs::write(root.join("seed.json"), "{}").unwrap();
    let error = cli(root, &root.join("cache"), &["expand", "input.plumb"]);
    assert_eq!(error["exit_code"], 2);
    assert!(error["message"].as_str().unwrap().contains("SHA-256"));
    let tampered = session.call(
        2,
        "impact",
        json!({"target":"input.plumb","symbol":"seed.json"}),
    );
    assert_eq!(tampered["result"], error);
    session.finish();
}

#[test]
fn inspection_resolves_the_physical_axis_and_keeps_the_release_label() {
    let tmp = workspace(
        r#"
role lab.time: s
role lab.distance(t: lab.time): m
artifact epochs: Axes from "axis.json" rows 2 coordinates (t: lab.time from "elapsed")
measurement raw: Vector[epochs, m] { value 2 m noise gaussian(sigma = 1 m) }
theory trial { param speed in [0, 3] m/s }
compare at_times: raw ~ trial accept chi2 <= 9 by consistency_graph
"#,
    );
    let root = tmp.path();
    let axis = json!({"schema_version":"plumb.axis_manifest/v1","id":"epochs","items":[
        {"id":"near","role":"lab.distance","unit":"m","coordinate":"elapsed=250 ms"},
        {"id":"far","role":"lab.distance","unit":"m","coordinate":"elapsed=3000 ms"}
    ]});
    fs::write(root.join("axis.json"), axis.to_string()).unwrap();
    let result = inspect(root, &["expand", "input.plumb"]);
    let signature = json!([{"name":"t","role":"<entry>::lab.time","expected_unit":"s"}]);
    assert_eq!(
        node(&result, "<entry>::lab.distance")["coordinates"],
        signature
    );
    let component = &node(&result, "<entry>::epochs")["coordinates"][0]["components"][0];
    assert_eq!(component["name"], "t");
    assert_eq!(component["source_key"], "elapsed");
    assert_eq!(component["role"], "<entry>::lab.time");
    assert_eq!(component["coherent_value"]["coefficient"], "1/4");
    edge(
        &result,
        "<entry>::epochs",
        "coordinate_role",
        "<entry>::lab.time",
    );
    edge(
        &result,
        "<entry>::lab.distance",
        "coordinate_role",
        "<entry>::lab.time",
    );
    let requirements = cli(root, &root.join("cache"), &["requirements", "input.plumb"]);
    let role = &requirements["observations"]["raw"]["roles"]["lab.distance"];
    assert_eq!(role["coordinates"], signature, "{requirements}");
    assert_eq!(role["coordinate_axes"], json!(["t"]));
    assert_eq!(
        requirements["open_goals"][0]["coordinate_axes"],
        json!(["t"])
    );
}

#[test]
fn impact_tracks_the_parameter_instance_used_by_inherited_clauses() {
    let source = r#"
role lab.signal
measurement observed: lab.signal = 2 +- 0.1 {}
theory root {
  param cap in [0, 1]
  param x in [0, 4]
  where x <= root.cap
  predict lab.signal = x
}
theory first extends root { override def cap = 1 }
theory second extends first { override def cap = 2 }
compare low: observed ~ first accept chi2 <= 1 by consistency_graph
compare high: observed ~ second accept chi2 <= 1 by consistency_graph
"#;
    let tmp = workspace(source);
    let root = tmp.path();
    let result = inspect(root, &["expand", "input.plumb"]);
    edge(
        &result,
        "<entry>::first/constraint/<entry>::root/1",
        "validity",
        "<entry>::first/member/cap",
    );
    edge(
        &result,
        "<entry>::second/constraint/<entry>::root/1",
        "validity",
        "<entry>::second/member/cap",
    );
    assert_eq!(
        impact(root, "first.cap")["impact"]["obligations"],
        json!(["<entry>::low"])
    );
    assert_eq!(
        impact(root, "second.cap")["impact"]["obligations"],
        json!(["<entry>::high"])
    );
    assert_eq!(impact(root, "root.cap")["impact"]["obligations"], json!([]));

    let helper = workspace(&format!(
        "def boundary() = root.cap\n{}",
        source.replace("<= root.cap", "<= boundary()")
    ));
    assert_eq!(
        impact(helper.path(), "second.cap")["impact"]["obligations"],
        json!(["<entry>::high"])
    );
}
