use plumb::evaluate::num::q_from_str;
use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

const TOWER: &str = "examples/cosmology/derivation_tower";
const AUDIT: &str = "cosmology/derivation_tower/growth_audit.plumb";
const PERTURBATIONS: &str = "cosmology/derivation_tower/perturbations.plumb";
const LEAN_PREMISE: &str = "math.cand.rvm_matter_era_growth";
const ODE_PREMISE: &str = "numeric.cand.rvm_growth_rate_surrogate";
const START_PREMISE: &str = "numeric.cand.rvm_growth_start";
const SHIFT_PREMISE: &str = "numeric.cand.rvm_fsigma8_shift";
const GROWTH_BLOCK: &str = "running_vacuum_growth_checks::growth_desi";

fn copy_tower(root: &Path) {
    let dir = root.join("cosmology/derivation_tower");
    fs::create_dir_all(dir.join("formal")).unwrap();
    for name in [
        "action.plumb",
        "background.plumb",
        "perturbations.plumb",
        "growth_checks.plumb",
        "growth_audit.plumb",
        "formal/Growth.lean",
        "formal/lakefile.toml",
        "formal/lake-manifest.json",
    ] {
        fs::copy(Path::new(TOWER).join(name), dir.join(name)).unwrap();
    }
}

fn plumb(root: &Path, args: &[&str]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_plumb"))
        .current_dir(root)
        .env("PLUMB_CACHE_DIR", root.join("../cache"))
        .env("PLUMB_LEAN_CACHE", root.join("../lean-cache"))
        .args(args)
        .output()
        .unwrap()
}

fn json(root: &Path, args: &[&str]) -> Value {
    let out = plumb(root, args);
    assert!(out.status.success(), "{args:?}: {out:?}");
    serde_json::from_slice(&out.stdout).unwrap()
}

fn findings(root: &Path) -> Value {
    let out = plumb(root, &["check", PERTURBATIONS, "--json"]);
    serde_json::from_slice::<Value>(&out.stdout).unwrap_or_else(|e| panic!("{e}: {out:?}"))["findings"].clone()
}

fn entry<'a>(axioms: &'a Value, bucket: &str, id: &str) -> Option<&'a Value> {
    axioms[bucket]
        .as_array()
        .unwrap()
        .iter()
        .find(|a| a["id"] == id)
}

fn edit(path: &Path, from: &str, to: &str) {
    let text = fs::read_to_string(path).unwrap();
    assert!(text.contains(from), "{from:?} not in {}", path.display());
    fs::write(path, text.replacen(from, to, 1)).unwrap();
}

fn lean_available(root: &Path) -> bool {
    let info = json(root, &["doctor", "--lean", "--json"]);
    let backend = &info["backend"];
    let available = info["available"] == true
        && !backend["lake"].is_null()
        && ["bwrap", "namespace", "sandbox_exec"]
            .iter()
            .any(|p| !backend[*p].is_null());
    assert!(
        available || std::env::var("PLUMB_REQUIRE_LEAN").as_deref() != Ok("1"),
        "The growth tower requires a sandboxed Lean and Lake toolchain: {info}"
    );
    available
}

#[test]
fn the_growth_layer_discharges_its_premises_with_lean_and_ode_residual() {
    let temp = tempfile::tempdir().unwrap();
    let root = temp.path().join("ws");
    copy_tower(&root);
    if !lean_available(&root) {
        return;
    }
    let tower = root.join("cosmology/derivation_tower");
    let lock = |root: &Path| assert!(plumb(root, &["lock", "."]).status.success());
    lock(&root);

    let axioms = json(&root, &["--json", "axioms", AUDIT]);
    let lean = &entry(&axioms, "discharged", LEAN_PREMISE).unwrap()["discharged_by"];
    assert_eq!(lean["checker"], "lean", "{axioms}");
    assert_eq!(lean["theorem"], "Growth.matter_era_attractor", "{axioms}");
    let ode = &entry(&axioms, "discharged", ODE_PREMISE).unwrap()["discharged_by"];
    assert_eq!(ode["checker"], "ode_residual", "{axioms}");
    for premise in [START_PREMISE, SHIFT_PREMISE] {
        let discharge = &entry(&axioms, "discharged", premise)
            .unwrap_or_else(|| panic!("{premise} was not discharged: {axioms}"))["discharged_by"];
        assert_eq!(discharge["checker"], "interval_enclosure", "{axioms}");
    }
    let goals = json(&root, &["--json", "goals", AUDIT]);
    assert!(!goals.to_string().contains(LEAN_PREMISE), "{goals}");
    assert!(!goals.to_string().contains(START_PREMISE), "{goals}");

    let audit_dir = temp.path().join("audit");
    let out = plumb(
        &root,
        &["audit", AUDIT, "--out", audit_dir.to_str().unwrap()],
    );
    assert!(out.status.success(), "{out:?}");
    let receipt: Value =
        serde_json::from_slice(&fs::read(audit_dir.join("receipt.json")).unwrap()).unwrap();
    let summary = &receipt["body"]["audit_summary"];
    assert_eq!(summary["status"], "consistent", "{summary}");
    let complexity = &summary["complexity"];
    let price = complexity["price"].as_u64().unwrap();
    assert!(price <= 12, "{complexity}");
    eprintln!("Running-vacuum growth audit price: {price}");
    // The running-vacuum prediction carries the shift, so the DESI reading stays unshifted.
    let blocks = &receipt["body"]["findings"];
    let shared = |block: &str| -> Vec<String> {
        blocks[block]["active_biases"]
            .as_array()
            .unwrap_or_else(|| panic!("{block}: {blocks}"))
            .iter()
            .filter_map(Value::as_str)
            .filter(|bias| bias.contains(".shared."))
            .map(str::to_owned)
            .collect()
    };
    for block in [GROWTH_BLOCK, "running_vacuum_growth_checks::global_joint"] {
        assert_eq!(
            shared(block),
            ["running_vacuum_growth.shared.rvm_fsigma8_shift"],
            "{block}"
        );
    }
    assert!(
        shared("running_vacuum_growth_checks::shear_s8").is_empty(),
        "{blocks}"
    );
    let growth = &blocks[GROWTH_BLOCK];
    assert!(
        growth["assumptions"]["assumptions"]
            .get(SHIFT_PREMISE)
            .is_some(),
        "{growth}"
    );

    fs::write(
        root.join("growth_comparison.plumb"),
        r#"
import std.cosmology.lss.growth (desi_dr1_lrg2_fsigma8)
import cosmology.derivation_tower.growth_audit (running_vacuum_growth)
compare growth_point: desi_dr1_lrg2_fsigma8 ~ running_vacuum_growth
  at om = 0.3, nu = 0, sigma8 = 0.79
  accept chi2 <= 9
  expect compared
  by bounded_gaussian
"#,
    )
    .unwrap();
    let fixed = json(&root, &["check", "growth_comparison.plumb", "--json"]);
    let measures = &fixed["findings"]["growth_point"]["measures"];
    let read = |key: &str| {
        q_from_str(
            measures[key]
                .as_str()
                .unwrap_or_else(|| panic!("missing {key}: {measures}")),
        )
        .unwrap()
    };
    assert!(
        read("chi2.hi") - read("chi2.lo") > q_from_str("0.06").unwrap(),
        "{measures}"
    );

    let perturbations = tower.join("perturbations.plumb");
    let remainder = "def rvm_growth_remainder_coefficient = ";
    let correct = format!("{remainder}0.15");
    let too_small = format!("{remainder}0.1");
    edit(&perturbations, &correct, &too_small);
    lock(&root);
    let report = findings(&root);
    let start = &report["rvm_growth_start_remainder"]["disposition"]["outcome"];
    assert_eq!(start["outcome"], "conflict", "{start}");
    let shift = &report["rvm_fsigma8_absolute_shift"]["disposition"];
    assert_eq!(shift["reason"], "blocked_by_upstream", "{shift}");
    edit(&perturbations, &too_small, &correct);

    edit(&perturbations, "residual <= 0.03", "residual <= 0.003");
    lock(&root);
    let report = findings(&root);
    let ode = &report["rvm_growth_rate_trajectory"]["disposition"]["outcome"];
    assert_eq!(ode["outcome"], "conflict", "{ode}");
    let axioms = json(&root, &["--json", "axioms", AUDIT]);
    assert!(
        entry(&axioms, "open_premises", ODE_PREMISE).is_some(),
        "{axioms}"
    );

    edit(
        &tower.join("formal/Growth.lean"),
        "exact neg_of_pos hAA hAC hZA hNA hLI hAL slope_pos",
        "sorry",
    );
    lock(&root);
    let report = findings(&root);
    let lean = &report["rvm_matter_era_growth"]["disposition"];
    assert_eq!(lean["disposition"], "blocked", "{lean}");
    assert!(
        lean["detail"].as_str().unwrap().contains("sorryAx"),
        "{lean}"
    );
    let start = &report["rvm_growth_start_remainder"]["disposition"];
    assert_eq!(start["reason"], "blocked_by_upstream", "{start}");
    let goals = json(&root, &["--json", "goals", AUDIT]);
    assert!(goals.to_string().contains(LEAN_PREMISE), "{goals}");
}
