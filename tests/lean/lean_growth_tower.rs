use serde_json::Value;
use std::fs;
use std::path::Path;
use std::process::{Command, Output};

const TOWER: &str = "examples/cosmology/derivation_tower";
const AUDIT: &str = "cosmology/derivation_tower/growth_audit.plumb";
const PERTURBATIONS: &str = "cosmology/derivation_tower/perturbations.plumb";
const LEAN_PREMISE: &str = "math.cand.rvm_matter_era_growth";
const ODE_PREMISE: &str = "numeric.cand.rvm_growth_rate_surrogate";

fn copy_tower(root: &Path) {
    let dir = root.join("cosmology/derivation_tower");
    fs::create_dir_all(dir.join("formal")).unwrap();
    for name in [
        "action.plumb",
        "background.plumb",
        "perturbations.plumb",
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
    assert!(entry(&axioms, "open_premises", "regime.cand.rvm_growth_start").is_some());
    let goals = json(&root, &["--json", "goals", AUDIT]);
    assert!(!goals.to_string().contains(LEAN_PREMISE), "{goals}");

    edit(
        &tower.join("perturbations.plumb"),
        "residual <= 0.03",
        "residual <= 0.003",
    );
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
    let goals = json(&root, &["--json", "goals", AUDIT]);
    assert!(goals.to_string().contains(LEAN_PREMISE), "{goals}");
}
