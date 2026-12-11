use serde_json::Value;
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::{Command, Output},
};

const UNAVAILABLE_PROJECT_PIN: &str = "leanprover/lean4:v4.998.0";
const UNAVAILABLE_WORKSPACE_PIN: &str = "leanprover/lean4:v4.999.0";

struct Workspace {
    temp: tempfile::TempDir,
    root: PathBuf,
}

impl Workspace {
    fn new(source: &str) -> Self {
        let temp = tempfile::tempdir().unwrap();
        let root = temp.path().join("workspace");
        fs::create_dir(&root).unwrap();
        fs::write(root.join("main.plumb"), source).unwrap();
        Self { temp, root }
    }

    fn cli(&self, args: &[&str]) -> Value {
        let output = Command::new(env!("CARGO_BIN_EXE_plumb"))
            .current_dir(&self.root)
            .env("PLUMB_LEAN_CACHE", self.temp.path().join("cache"))
            .args(args)
            .arg("--json")
            .output()
            .unwrap();
        assert!(
            output.status.success(),
            "{args:?}: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        serde_json::from_slice(&output.stdout).unwrap()
    }

    fn proof(&self) -> Value {
        self.cli(&["check", "main.plumb"])["findings"]["proof"].clone()
    }
}

fn sandboxed(doctor: &Value) -> bool {
    doctor["available"] == true
        && (!doctor["backend"]["bwrap"].is_null()
            || !doctor["backend"]["namespace"].is_null()
            || !doctor["backend"]["sandbox_exec"].is_null())
}

fn verified(finding: &Value) {
    assert_eq!(
        finding["disposition"]["outcome"]["method"], "machine_checked_certificate",
        "{finding}"
    );
}

fn successful(output: Output) -> String {
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}

#[test]
fn full_module_sidecars_bind_the_target_and_refuse_forbidden_axioms() {
    let ws = Workspace::new("claim proof : 1 == 1 by lean \"proof.lean\"\n");
    let doctor = ws.cli(&["doctor", "--lean"]);
    if !sandboxed(&doctor) {
        eprintln!("Skipping module verification without sandboxed Lean: {doctor}");
        return;
    }
    let path = ws.root.join("proof.lean");
    for body in [
        "by decide +kernel",
        "/- Proof /- with a nested comment -/ -/\nimport Std\ntheorem plumb_checked : (1 : Rat) = 1 := rfl\n",
        "-- Standalone Lean declaration\ntheorem plumb_checked : (1 : Rat) = 1 := rfl\n",
    ] {
        fs::write(&path, body).unwrap();
        verified(&ws.proof());
    }
    fs::write(&path, "theorem plumb_checked : (1 : Nat) = 1 := rfl\n").unwrap();
    assert_eq!(ws.proof()["disposition"]["reason"], "domain_violation");
    for body in [
        "import Std\ntheorem plumb_checked : (1 : Rat) = 1 := by sorry\n",
        "import Std\naxiom cheat : (1 : Rat) = 1\ntheorem plumb_checked : (1 : Rat) = 1 := cheat\n",
        "import Std\ntheorem plumb_checked : (1 : Rat) = 1 := by native_decide\n",
    ] {
        fs::write(&path, body).unwrap();
        let result = ws.proof();
        assert_eq!(
            result["disposition"]["reason"], "domain_violation",
            "{result}"
        );
        let detail = result["disposition"]["detail"].as_str().unwrap();
        assert!(
            detail.contains("not permitted")
                || detail.contains("forbidden axiom")
                || detail.contains("Illegal axiom")
                || detail.contains("sorry"),
            "{detail}"
        );
    }
}

#[test]
fn kernel_replay_follows_mutual_inductives_recursors_and_opaque_theorems() {
    let ws = Workspace::new("");
    let doctor = ws.cli(&["doctor", "--lean"]);
    if doctor["available"] != true {
        eprintln!("Skipping kernel replay without Lean: {doctor}");
        return;
    }
    let lean = Path::new(doctor["backend"]["lean"].as_str().unwrap());
    let path = env::var_os("PATH").unwrap_or_default();
    let path = env::join_paths(
        lean.parent()
            .into_iter()
            .map(Path::to_path_buf)
            .chain(env::split_paths(&path)),
    )
    .unwrap();
    let command = |args: &[&str]| {
        Command::new(lean)
            .current_dir(&ws.root)
            .env_remove("LEAN_PATH")
            .env("PATH", &path)
            .args(args)
            .output()
            .unwrap()
    };
    fs::create_dir(ws.root.join("trusted")).unwrap();
    fs::create_dir(ws.root.join("build")).unwrap();
    fs::write(
        ws.root.join("PlumbTarget.lean"),
        "import Std\nabbrev PlumbChallenge.Target : Prop := (1 : Rat) = 1\n",
    )
    .unwrap();
    fs::write(
        ws.root.join("VerifyKernel.lean"),
        include_str!("../../crates/plumb-io/src/runner/VerifyKernel.lean"),
    )
    .unwrap();
    successful(command(&[
        "-o",
        "trusted/PlumbTarget.olean",
        "PlumbTarget.lean",
    ]));

    let replay = |source: &str| {
        fs::write(ws.root.join("Solution.lean"), source).unwrap();
        successful(command(&["-o", "build/Solution.olean", "Solution.lean"]));
        command(&["--run", "VerifyKernel.lean", "trusted", "build"])
    };
    let proof = r#"import Std
mutual
  inductive ProofTree where
    | leaf : (1 : Rat) = 1 → ProofTree
    | branch : ProofForest → ProofTree
  inductive ProofForest where
    | single : ProofTree → ProofForest
end

theorem extractProof (tree : ProofTree) : (1 : Rat) = 1 :=
  ProofTree.rec (motive_1 := fun _ => (1 : Rat) = 1)
    (motive_2 := fun _ => (1 : Rat) = 1)
    (fun proof => proof) (fun _ proof => proof) (fun _ proof => proof) tree

axiom customAxiom : (1 : Rat) = 1
theorem intermediate : (1 : Rat) = 1 := rfl
theorem plumb_checked : (1 : Rat) = 1 :=
  extractProof (.branch (.single (.leaf intermediate)))
"#;
    let cases: [(&str, &[&str]); 3] = [
        ("rfl", &[]),
        ("by sorry", &["sorryAx"]),
        ("customAxiom", &["customAxiom"]),
    ];
    for (body, expected) in cases {
        let source = proof.replace(":= rfl", &format!(":= {body}"));
        let report = successful(replay(&source));
        let forbidden: Vec<_> = report
            .trim()
            .split(',')
            .filter(|axiom| !matches!(*axiom, "" | "Classical.choice" | "Quot.sound" | "propext"))
            .collect();
        assert_eq!(forbidden, expected);
    }
    let mismatch = replay("import Std\ntheorem plumb_checked : (1 : Nat) = 1 := rfl\n");
    assert!(!mismatch.status.success());
    assert!(String::from_utf8_lossy(&mismatch.stderr).contains("theorem type differs"));
}

#[test]
fn lean_init_puts_the_lowered_target_in_the_scaffold() {
    let ws = Workspace::new("def two = 2\nclaim proof : two == 2 by lean \"proofs/proof.lean\"\n");
    let target = ws.cli(&["lean", "goal", "main.plumb", "--claim", "proof"]);
    let target = target[0]["proposition"].as_str().unwrap();
    ws.cli(&["lean", "init", "main.plumb", "--claim", "proof"]);
    assert_eq!(
        fs::read_to_string(ws.root.join("proofs/proof.lean")).unwrap(),
        format!("-- Target: {target}\nby decide +kernel\n")
    );
    if ws.cli(&["doctor", "--lean"])["available"] == true {
        verified(&ws.proof());
    }
}

#[test]
fn lake_verification_reuses_local_packages_despite_unavailable_pins() {
    let ws = Workspace::new(
        "claim proof : 1 == 1 by lean theorem Demo.valid from lake \"formal\" module Demo\n",
    );
    let doctor = ws.cli(&["doctor", "--lean"]);
    if !sandboxed(&doctor) || doctor["backend"]["lake"].is_null() {
        eprintln!("Skipping local project verification without sandboxed Lean and Lake: {doctor}");
        return;
    }
    fs::write(ws.root.join("lean-toolchain"), UNAVAILABLE_WORKSPACE_PIN).unwrap();
    let with_pin = ws.cli(&["doctor", "--lean"]);
    assert_eq!(with_pin["available"], true, "{with_pin}");
    assert_eq!(with_pin["backend"]["version"], doctor["backend"]["version"]);
    let project = ws.root.join("formal");
    let package = project.join(".lake/packages/dependency");
    fs::create_dir_all(&package).unwrap();
    fs::write(project.join("lean-toolchain"), UNAVAILABLE_PROJECT_PIN).unwrap();
    fs::write(
        project.join("lakefile.toml"),
        r#"name = "formal"
[[require]]
name = "dependency"
path = ".lake/packages/dependency"
[[lean_lib]]
name = "Demo"
"#,
    )
    .unwrap();
    let proof = "import Dependency\ntheorem Demo.valid : (1 : Rat) = 1 := dependencyFact\n";
    fs::write(project.join("Demo.lean"), proof).unwrap();
    fs::write(
        package.join("lakefile.toml"),
        "name = \"dependency\"\n[[lean_lib]]\nname = \"Dependency\"\n",
    )
    .unwrap();
    fs::write(
        package.join("Dependency.lean"),
        "import Std\ntheorem dependencyFact : (1 : Rat) = 1 := rfl\n",
    )
    .unwrap();
    let lake = doctor["backend"]["lake"].as_str().unwrap();
    successful(
        Command::new(lake)
            .current_dir(&project)
            .args(["build", "+Demo"])
            .output()
            .unwrap(),
    );
    let manifest = project.join("lake-manifest.json");
    let manifest_bytes = fs::read(&manifest).unwrap();
    let targets = [
        project.join(".lake/build/lib/lean/Demo.olean"),
        package.join(".lake/build/lib/lean/Dependency.olean"),
        manifest.clone(),
    ];
    let snapshot = || {
        targets.each_ref().map(|path| {
            (
                fs::read(path).unwrap(),
                fs::metadata(path).unwrap().modified().unwrap(),
            )
        })
    };
    let before = snapshot();
    let receipt = ws.cli(&["check", "main.plumb", "--out", "receipt"]);
    let persisted: Value =
        serde_json::from_slice(&fs::read(ws.root.join("receipt/receipt.json")).unwrap()).unwrap();
    assert_eq!(persisted, receipt);
    let finding = &persisted["body"]["findings"]["proof"];
    verified(finding);
    let measures = &finding["measures"];
    assert_eq!(measures["toolchain"], doctor["backend"]["version"]);
    assert_eq!(measures["declared_toolchain"], UNAVAILABLE_PROJECT_PIN);
    assert_eq!(measures["lake_packages"], "dependency");
    assert_eq!(before, snapshot());

    fs::remove_file(&manifest).unwrap();
    verified(&ws.proof());
    assert!(!manifest.exists(), "Lake wrote into the source workspace");
    fs::write(&manifest, manifest_bytes).unwrap();

    // A warm artifact must not suppress changes to pinned project sources.
    fs::write(
        project.join("Demo.lean"),
        proof.replace("dependencyFact", "by sorry"),
    )
    .unwrap();
    assert_eq!(ws.proof()["disposition"]["reason"], "domain_violation");

    // Lake's warm trace still reports success. Lean refuses the invalid dependency header.
    fs::write(project.join("Demo.lean"), proof).unwrap();
    fs::write(&targets[1], b"foreign Lean artifact").unwrap();
    let corrupted = ws.proof();
    assert_eq!(corrupted["disposition"]["reason"], "domain_violation");
    let detail = corrupted["disposition"]["detail"].as_str().unwrap();
    assert!(detail.contains("Solution.lean"), "{detail}");
    assert!(detail.contains("Dependency.olean"), "{detail}");
    assert!(detail.contains("invalid header"), "{detail}");
    assert!(!detail.contains("Run `lake build`"), "{detail}");
    assert!(!detail.contains(".tmp"), "{detail}");
    assert_eq!(fs::read(&targets[1]).unwrap(), b"foreign Lean artifact");
    fs::write(&targets[1], &before[1].0).unwrap();

    fs::write(project.join("Demo.lean"), "theorem Demo.valid :").unwrap();
    let build_error = ws.proof();
    assert_eq!(build_error["disposition"]["reason"], "domain_violation");
    let detail = build_error["disposition"]["detail"].as_str().unwrap();
    assert!(detail.contains("Demo.lean"), "{detail}");
    assert!(detail.contains("Run `lake build` in formal"), "{detail}");
    assert!(!detail.contains(".tmp"), "{detail}");

    fs::write(
        project.join("Demo.lean"),
        "theorem Demo.valid : (1 : Nat) = 1 := rfl\n",
    )
    .unwrap();
    let proof_error = ws.proof();
    assert_eq!(proof_error["disposition"]["reason"], "domain_violation");
    let detail = proof_error["disposition"]["detail"].as_str().unwrap();
    assert!(
        detail.to_ascii_lowercase().contains("type mismatch"),
        "{detail}"
    );
    assert!(!detail.contains("Run `lake build`"), "{detail}");
}

#[test]
fn a_lean_proof_discharges_a_premise_stated_in_an_imported_module() {
    let ws = Workspace::new(
        "import action\nclaim proof : 1 == 1\n  discharges math.unit\n  by lean \"proof.lean\"\nrole toy.signal : Dimensionless\ntheory model {\n  param a : Dimensionless\n  predict toy.signal = a assuming math.unit\n}\nmeasurement reading : toy.signal = 1 +- 1\ncompare fits : reading ~ model\n  at a = 1\n  accept chi2 <= 4\n  by gaussian_ldlt\n",
    );
    let doctor = ws.cli(&["doctor", "--lean"]);
    if !sandboxed(&doctor) {
        eprintln!("Skipping cross-file Lean discharge without sandboxed Lean: {doctor}");
        return;
    }
    fs::write(
        ws.root.join("action.plumb"),
        "assumption math.unit : MathematicalPremise \"One is one.\"\n  states 1 == 1\n",
    )
    .unwrap();
    fs::write(ws.root.join("proof.lean"), "by decide +kernel").unwrap();
    let report = ws.cli(&["axioms", "main.plumb"]);
    let discharged = &report["discharged"][0];
    assert_eq!(discharged["id"], "math.unit", "{report}");
    let proof = &discharged["discharged_by"];
    assert_eq!(proof["claim"], "proof");
    assert_eq!(proof["checker"], "lean");
    assert!(proof["theorem"].is_string(), "{proof}");
    assert!(proof["axioms"].is_array(), "{proof}");
}
