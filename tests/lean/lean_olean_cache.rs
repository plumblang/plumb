use plumb::evidence::sha256_hex;
use serde_json::Value;
use std::{
    fs,
    os::unix::fs::{MetadataExt, PermissionsExt, symlink},
    path::{Path, PathBuf},
    process::{Command, Output},
};

const MANIFEST: &str = r#"{
  "version":"1.3.0", "name":"formal", "packagesDir":".lake/packages",
  "packages":[{"name":"dep_lib","type":"git","url":"https://example.invalid/dep_lib.git",
    "rev":"0123456789012345678901234567890123456789","inherited":false}]
}"#;
const DEP_REV: &str = "0123456789012345678901234567890123456789";
const RAT_AXIOMS: &str = "Quot.sound, propext";
const SIMPLE_CONFIG: &str = "name = \"formal\"\n[[lean_lib]]\nname = \"Demo\"\n";
const DEP_CONFIG: &str = concat!(
    "name = \"formal\"\nversion = \"1.0.0\"\ndefaultTargets = [\"Demo\"]\n",
    "[[lean_lib]]\nname = \"Demo\"\n[[require]]\nname = \"dep_lib\"\n",
    "git = \"https://example.invalid/dep_lib.git\"\n",
);

struct Workspace {
    _temp: tempfile::TempDir,
    root: PathBuf,
    cache: PathBuf,
}

impl Workspace {
    fn new() -> Self {
        let temp = tempfile::tempdir().unwrap();
        let home = temp.path().canonicalize().unwrap();
        let root = home.join("workspace");
        let cache = home.join("oleans");
        fs::create_dir_all(root.join("formal")).unwrap();
        fs::create_dir(&cache).unwrap();
        fs::set_permissions(&cache, fs::Permissions::from_mode(0o700)).unwrap();
        Self {
            _temp: temp,
            root,
            cache,
        }
    }

    fn write(&self, path: &str, text: &str) {
        fs::write(self.root.join(path), text).unwrap();
    }

    fn command(&self) -> Command {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_plumb"));
        cmd.current_dir(&self.root)
            .env("PLUMB_LEAN_CACHE", self.cache.with_file_name("private"))
            .env("PLUMB_LEAN_OLEAN_CACHE", &self.cache);
        cmd
    }

    fn lock(&self) -> Value {
        success(self.command().arg("lock").arg(".").output().unwrap());
        serde_json::from_slice(&fs::read(self.root.join("plumb.lock")).unwrap()).unwrap()
    }

    fn doctor(&self) -> Value {
        json(
            self.command()
                .args(["doctor", "--lean", "--json"])
                .output()
                .unwrap(),
        )
    }

    fn check(&self) -> Value {
        json(
            self.command()
                .args(["check", "main.plumb", "--json"])
                .output()
                .unwrap(),
        )
    }

    fn claim(&self, theorem: &str) {
        self.write(
            "main.plumb",
            &format!("claim proof : 1 == 1 by lean theorem Demo.{theorem} from lake \"formal\" module Demo\n"),
        );
    }

    fn package_lib(&self, version: &str) -> PathBuf {
        self.cache
            .join("packages/dep_lib")
            .join(DEP_REV)
            .join(version)
            .join("lib/lean")
    }
}

fn success(output: Output) -> Vec<u8> {
    assert!(
        output.status.success(),
        "{}\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    output.stdout
}

fn json(output: Output) -> Value {
    serde_json::from_slice(&success(output)).unwrap()
}

fn local_lean(doctor: &Value) -> Option<&Path> {
    let backend = &doctor["backend"];
    let sandbox = backend["bwrap"].is_string()
        || backend["namespace"].is_string()
        || backend["sandbox_exec"].is_string();
    if sandbox && let Some(lean) = backend["lean"].as_str() {
        return Some(Path::new(lean));
    }
    assert_ne!(
        std::env::var("PLUMB_REQUIRE_LEAN").as_deref(),
        Ok("1"),
        "Lean cache verification requires a sandboxed Lean toolchain: {doctor}",
    );
    None
}

fn compile(lean: &Path, workspace: &Workspace, lib: &Path, module: &str, source: &str) {
    let src = workspace.cache.with_file_name("dependency-source");
    fs::create_dir_all(lib).unwrap();
    fs::create_dir_all(&src).unwrap();
    let input = format!("{module}.lean");
    let input_path = src.join(&input);
    fs::create_dir_all(input_path.parent().unwrap()).unwrap();
    fs::create_dir_all(lib.join(&input).parent().unwrap()).unwrap();
    fs::write(input_path, source).unwrap();
    success(
        Command::new(lean)
            .current_dir(src)
            .env("LEAN_PATH", lib)
            .arg("-o")
            .arg(lib.join(format!("{module}.olean")))
            .arg(input)
            .output()
            .unwrap(),
    );
}

fn assert_verified(report: &Value, theorem: &str, axioms: &str) {
    let finding = &report["findings"]["proof"];
    assert_eq!(
        finding["disposition"]["outcome"]["outcome"], "conditional_result",
        "{report}"
    );
    assert_eq!(finding["measures"]["axioms"], axioms, "{report}");
    assert_eq!(
        finding["premise_admissibility"]["witness"],
        format!("Demo.{theorem}"),
        "{report}"
    );
}

fn assert_refused(report: &Value, reason: &str, detail: &str) {
    let disposition = &report["findings"]["proof"]["disposition"];
    assert_eq!(disposition["reason"], reason, "{report}");
    assert!(
        disposition["detail"].as_str().unwrap().contains(detail),
        "{report}"
    );
}

#[test]
fn real_claim_requires_trusted_mathlib_and_refuses_workspace_shadowing() {
    let workspace = Workspace::new();
    let info = workspace.doctor();
    let Some(lean) = local_lean(&info) else {
        return;
    };
    workspace.write("lean-toolchain", "leanprover/lean4:v4.0.0-nonexistent");
    workspace.write(
        "formal/lean-toolchain",
        "leanprover/lean4:v4.0.1-nonexistent",
    );
    workspace.write("formal/lakefile.toml", SIMPLE_CONFIG);
    workspace.write(
        "formal/lake-manifest.json",
        r#"{"version":"1.3.0","packages":[
          {"name":"mathlib","type":"git","inputRev":"main"},
          {"name":"support","type":"path","dir":"support"}
        ]}"#,
    );
    let claim = |expected| {
        workspace.write(
            "main.plumb",
            &format!("claim proof : sqrt(4) == {expected} by lean theorem Demo.target from lake \"formal\" module Demo"),
        );
    };
    let theorem = |expected| {
        format!(
            "import Mathlib.Data.Real.Sqrt\ntheorem Demo.target : (0 : Real) ≤ 4 ∧ Real.sqrt (4 : Real) = {expected} := ⟨by decide, rfl⟩"
        )
    };
    let workspace_lib = workspace
        .root
        .join("formal/.lake/packages/mathlib/.lake/build/lib/lean");
    let trusted_lib = workspace.cache.join("lib/lean");
    // These stand-ins isolate library selection at the point sqrt(4).
    for (lib, definition) in [
        (&workspace_lib, "3"),
        (&trusted_lib, "if x = 4 then 2 else 0"),
    ] {
        compile(
            lean,
            &workspace,
            lib,
            "Mathlib/Data/Real/Basic",
            "import Std\nabbrev Real := Rat",
        );
        compile(
            lean,
            &workspace,
            lib,
            "Mathlib/Data/Real/Sqrt",
            &format!(
                "import Mathlib.Data.Real.Basic\ndef Real.sqrt (x : Real) : Real := {definition}"
            ),
        );
    }

    claim(3);
    workspace.write("formal/Demo.lean", &theorem(3));
    let without_shared = json(
        workspace
            .command()
            .env_remove("PLUMB_LEAN_OLEAN_CACHE")
            .args(["check", "main.plumb", "--json"])
            .output()
            .unwrap(),
    );
    assert_refused(
        &without_shared,
        "backend_unavailable",
        "Real-valued Lean claims require a prebuilt Mathlib library in PLUMB_LEAN_OLEAN_CACHE",
    );
    assert_refused(&workspace.check(), "domain_violation", "");

    claim(2);
    workspace.write("formal/Demo.lean", &theorem(2));
    let report = workspace.check();
    assert_verified(&report, "target", RAT_AXIOMS);
    let finding = &report["findings"]["proof"];
    let goal = json(
        workspace
            .command()
            .args(["lean", "goal", "main.plumb", "--json"])
            .output()
            .unwrap(),
    );
    assert_eq!(
        goal[0]["imports"],
        serde_json::json!(["Mathlib.Data.Real.Sqrt"])
    );
    assert_eq!(
        finding["measures"]["statement_sha256"],
        goal[0]["statement_sha256"]
    );
    assert_eq!(finding["measures"]["toolchain"], info["backend"]["version"]);
    assert_eq!(
        finding["measures"]["lake_packages"],
        "mathlib@main, support"
    );
    assert!(!workspace.root.join("plumb.lock").exists());
    assert!(!workspace.root.join("formal/.lake/build").exists());
}

#[test]
fn workspace_built_libraries_are_replayed_without_a_shared_cache() {
    let workspace = Workspace::new();
    let info = workspace.doctor();
    let Some(lean) = local_lean(&info) else {
        return;
    };
    let command = || {
        let mut cmd = workspace.command();
        cmd.env_remove("PLUMB_LEAN_OLEAN_CACHE");
        cmd
    };
    let check = || {
        json(
            command()
                .args(["check", "main.plumb", "--json"])
                .output()
                .unwrap(),
        )
    };
    let replay = || {
        json(
            command()
                .env("PLUMB_LAKE_BIN", workspace.root.join("unavailable-lake"))
                .args(["check", "main.plumb", "--json"])
                .output()
                .unwrap(),
        )
    };

    workspace.write("formal/lakefile.toml", DEP_CONFIG);
    workspace.write("formal/lake-manifest.json", MANIFEST);
    workspace.write(
        "formal/Demo.lean",
        "import DepLib\ntheorem Demo.target : (1 : Rat) = 1 := dep_identity",
    );
    workspace.claim("target");
    let package = workspace
        .root
        .join("formal/.lake/packages/dep_lib/.lake/build/lib/lean");
    let rat_module = |text| compile(lean, &workspace, &package, "DepLib", text);
    rat_module("import Std\ntheorem dep_identity : (1 : Rat) = 1 := rfl");
    assert_verified(&check(), "target", RAT_AXIOMS);
    rat_module("import Std\naxiom dep_identity : (1 : Rat) = 1");
    assert_refused(
        &replay(),
        "domain_violation",
        "proof depends on a forbidden axiom",
    );

    fs::remove_file(workspace.root.join("formal/lakefile.toml")).unwrap();
    workspace.write(
        "formal/lakefile.lean",
        "import Lake\nopen Lake DSL\npackage formal\nlean_lib Demo",
    );
    workspace.write("main.plumb",
        r#"claim proof : forall x in (0, inf), x == x by lean theorem Demo.target from lake "formal" module Demo"#);
    let goal = json(
        command()
            .args(["lean", "goal", "main.plumb", "--json"])
            .output()
            .unwrap(),
    );
    assert_eq!(goal[0]["carrier"], "OrderedField");
    let proposition = goal[0]["proposition"].as_str().unwrap();
    let own = workspace.root.join("formal/.lake/build/lib/lean");
    let declarations = format!("import Std\ntheorem Demo.target : {proposition} := by intros; rfl");
    compile(lean, &workspace, &own, "Demo", &declarations);
    workspace.write("formal/Demo.lean", &declarations);
    let report = check();
    assert_verified(&report, "target", "");
    assert!(
        report["findings"]["proof"]["measures"]["proof_source_sha256"].is_null(),
        "{report}"
    );

    compile(
        lean,
        &workspace,
        &own,
        "Demo",
        &format!(
            "import Std\naxiom bad : {proposition}\ntheorem Demo.target : {proposition} := bad"
        ),
    );
    assert_refused(
        &replay(),
        "domain_violation",
        "proof depends on a forbidden axiom",
    );

    let lock = workspace.lock();
    assert!(
        lock["artifacts"]
            .as_object()
            .unwrap()
            .keys()
            .all(|path| !path.contains(".lake/") && !path.ends_with(".olean"))
    );
}

#[test]
fn pinned_external_modules_build_offline_and_are_reverified_after_tampering() {
    let workspace = Workspace::new();
    let info = workspace.doctor();
    assert_eq!(info["olean_cache_active"], true, "{info}");
    let Some(lean) = local_lean(&info) else {
        return;
    };
    let version = info["olean_cache_toolchain"].as_str().unwrap();
    let short_version = String::from_utf8(success(
        Command::new(lean).arg("--short-version").output().unwrap(),
    ))
    .unwrap();
    let pin = format!("leanprover/lean4:v{}\n", short_version.trim());
    assert_eq!(version, short_version.trim());
    workspace.write("formal/lean-toolchain", &pin);
    workspace.write("formal/lake-manifest.json", MANIFEST);
    workspace.write("formal/lakefile.toml", DEP_CONFIG);
    workspace.write("formal/Helper.lean", "module\npublic import DepLib\n");
    workspace.write("formal/Unused.lean", "import\n");
    workspace.write(
        "formal/Demo.lean",
        "import Helper\ntheorem Demo.target : (1 : Rat) = 1 := DepLib.identity\n",
    );
    workspace.claim("target");
    let lock = workspace.lock();
    let artifacts = lock["artifacts"].as_object().unwrap();
    assert!(artifacts.contains_key("formal/lake-manifest.json"));
    assert!(artifacts.contains_key("formal/lean-toolchain"));
    assert!(
        artifacts
            .keys()
            .all(|p| !p.contains(".lake/") && !p.ends_with(".olean"))
    );

    let lib = workspace.package_lib(version);
    compile(
        lean,
        &workspace,
        &lib,
        "DepLib",
        concat!(
            "module\npublic import Std\n",
            "mutual\n",
            "  public inductive Tag where\n    | selected\n    | other : Companion → Tag\n",
            "  public inductive Companion where\n    | empty\n    | next : Tag → Companion\n",
            "end\n",
            "public noncomputable def readTag (tag : Tag) : Rat :=\n",
            "  Tag.rec (motive_1 := fun _ => Rat) (motive_2 := fun _ => Rat)\n",
            "    1 (fun _ value => value) 0 (fun _ value => value) tag\n",
            "public theorem DepLib.identity : (1 : Rat) = 1 :=\n",
            "  Eq.trans (show (1 : Rat) = readTag .selected from rfl)\n",
            "    (Eq.mp (propext (Iff.rfl : (readTag .selected = 1) ↔ (readTag .selected = 1))) rfl)\n",
        ),
    );
    let output = workspace
        .command()
        .args(["check", "main.plumb", "--json", "--out", "receipt"])
        .output()
        .unwrap();
    assert_verified(&json(output)["body"], "target", RAT_AXIOMS);
    let receipt = fs::read_to_string(workspace.root.join("receipt/receipt.json")).unwrap();
    let body: Value = serde_json::from_str(&receipt).unwrap();
    assert_eq!(
        body["body"]["findings"]["proof"]["measures"]["axioms"],
        RAT_AXIOMS
    );
    assert_eq!(
        body["body"]["findings"]["proof"]["measures"]["lake_packages"],
        format!("dep_lib@{DEP_REV}")
    );
    assert!(!receipt.contains("goal_sha256") && !receipt.contains("olean_sha256"));
    assert!(!workspace.root.join("formal/.lake").exists());

    let bundled_lib = workspace
        .cache
        .join("manifests")
        .join(sha256_hex(MANIFEST.as_bytes()))
        .join(version)
        .join("lib/lean");
    fs::create_dir_all(bundled_lib.parent().unwrap()).unwrap();
    fs::rename(&lib, &bundled_lib).unwrap();
    assert_verified(&workspace.check(), "target", RAT_AXIOMS);
    compile(
        lean,
        &workspace,
        &bundled_lib,
        "DepLib",
        concat!(
            "module\npublic import Std\n",
            "public axiom rogue : (1 : Rat) = 1\n",
            "public theorem DepLib.identity : (1 : Rat) = 1 := rogue\n",
        ),
    );
    assert_refused(&workspace.check(), "domain_violation", "");

    compile(
        lean,
        &workspace,
        &bundled_lib,
        "DepLib",
        concat!(
            "module\npublic import Std\n",
            "public theorem DepLib.identity : True := True.intro\n",
        ),
    );
    assert_refused(&workspace.check(), "domain_violation", "Type mismatch");

    for (path, original) in [
        ("formal/lake-manifest.json", MANIFEST),
        ("formal/lean-toolchain", pin.as_str()),
    ] {
        workspace.write(path, &format!("{original} "));
        for args in [
            &["lock", "--check", "."][..],
            &["check", "--locked", "main.plumb"][..],
        ] {
            let output = workspace.command().args(args).output().unwrap();
            let error = String::from_utf8_lossy(&output.stderr);
            assert_eq!(output.status.code(), Some(2), "{error}");
            assert!(
                error.contains(path) && error.contains("does not match its lockfile pin"),
                "{error}"
            );
        }
        workspace.write(path, original);
    }
}

#[test]
fn warm_build_serves_a_second_theorem_and_replays_it() {
    let workspace = Workspace::new();
    let info = workspace.doctor();
    let Some(lean) = local_lean(&info) else {
        return;
    };
    if info["backend"]["lake"].is_null() {
        eprintln!("Warm Lake build verification requires Lake");
        return;
    }
    const FIRST: &str = "theorem Demo.first : (1 : Rat) = 1 := rfl\n";
    const SECOND: &str = "theorem Demo.second : (1 : Rat) = 1 := rfl\n";
    workspace.write("formal/lakefile.toml", SIMPLE_CONFIG);
    workspace.write("formal/Demo.lean", &format!("import Std\n{FIRST}{SECOND}"));
    workspace.claim("first");
    workspace.lock();
    assert_verified(&workspace.check(), "first", RAT_AXIOMS);
    let verify_memo = fs::read_dir(workspace.cache.with_file_name("private"))
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .find(|path| {
            fs::read_to_string(path).is_ok_and(|value| value == r#"["Quot.sound","propext"]"#)
        })
        .expect("verified result memo");
    let cold_memo = fs::File::open(&verify_memo).unwrap();
    assert_verified(&workspace.check(), "first", RAT_AXIOMS);
    assert_eq!(
        cold_memo.metadata().unwrap().ino(),
        verify_memo.metadata().unwrap().ino(),
        "the warm check should reuse the verification memo without replacing it"
    );

    let builds = workspace.cache.join("builds");
    let build = fs::read_dir(&builds)
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let lib = build.join("0");
    assert!(lib.join("Demo.olean").is_file());
    let cold_metadata = lib.join("Demo.olean").metadata().unwrap();
    workspace.claim("second");
    workspace.lock();
    assert_verified(&workspace.check(), "second", RAT_AXIOMS);
    assert_eq!(fs::read_dir(&builds).unwrap().count(), 1);
    assert_eq!(
        lib.join("Demo.olean")
            .metadata()
            .unwrap()
            .modified()
            .unwrap(),
        cold_metadata.modified().unwrap()
    );

    compile(
        lean,
        &workspace,
        &lib,
        "Demo",
        &format!(
            "import Std\n{FIRST}\naxiom rogue : (1 : Rat) = 1\ntheorem Demo.second : (1 : Rat) = 1 := rogue\n",
        ),
    );
    assert_refused(&workspace.check(), "domain_violation", "");
}

#[test]
fn cached_builds_keep_generated_lake_package_provenance() {
    let workspace = Workspace::new();
    let info = workspace.doctor();
    if local_lean(&info).is_none() || info["backend"]["lake"].is_null() {
        return;
    }
    workspace.write(
        "formal/lakefile.toml",
        &format!("{SIMPLE_CONFIG}\n[[require]]\nname = \"dependency\"\npath = \"vendor\"\n"),
    );
    fs::create_dir(workspace.root.join("formal/vendor")).unwrap();
    workspace.write(
        "formal/vendor/lakefile.toml",
        "name = \"dependency\"\n[[lean_lib]]\nname = \"Dependency\"\n",
    );
    workspace.write(
        "formal/vendor/Dependency.lean",
        "import Std\ntheorem dependencyFact : (1 : Rat) = 1 := rfl\n",
    );
    workspace.write(
        "formal/Demo.lean",
        "import Dependency\ntheorem Demo.target : (1 : Rat) = 1 := dependencyFact\n",
    );
    workspace.claim("target");

    let cold = workspace.check();
    assert_verified(&cold, "target", RAT_AXIOMS);
    assert_eq!(
        cold["findings"]["proof"]["measures"]["lake_packages"],
        "dependency"
    );
    let warm = workspace.check();
    assert_verified(&warm, "target", RAT_AXIOMS);
    assert_eq!(
        warm["findings"]["proof"]["measures"],
        cold["findings"]["proof"]["measures"]
    );
    assert!(!workspace.root.join("formal/lake-manifest.json").exists());
}

#[test]
fn cached_dependencies_stay_read_only_and_direct_build_honors_project_configuration() {
    let workspace = Workspace::new();
    let info = workspace.doctor();
    let Some(lean) = local_lean(&info) else {
        return;
    };
    let lib = workspace.package_lib(info["olean_cache_toolchain"].as_str().unwrap());
    compile(lean, &workspace, &lib, "DepLib", "import Std\n");
    let olean = lib.join("DepLib.olean");
    let original = fs::read(&olean).unwrap();
    const DEMO: &str = "import DepLib\ntheorem Demo.target : (1 : Rat) = 1 := rfl\n";
    workspace.write("formal/lake-manifest.json", MANIFEST);
    workspace.write("formal/lakefile.toml", DEP_CONFIG);
    workspace.write("formal/Demo.lean", DEMO);
    workspace.claim("target");
    workspace.lock();
    assert_verified(&workspace.check(), "target", RAT_AXIOMS);

    workspace.write(
        "formal/Demo.lean",
        &format!(
            "{DEMO}#eval IO.FS.writeFile {} \"forbidden write\"\n",
            serde_json::to_string(olean.to_str().unwrap()).unwrap(),
        ),
    );
    workspace.lock();
    let report = workspace.check();
    assert_refused(&report, "domain_violation", "DepLib.olean");
    let detail = report["findings"]["proof"]["disposition"]["detail"]
        .as_str()
        .unwrap()
        .to_lowercase();
    assert!(
        [
            "read-only file system",
            "permission denied",
            "operation not permitted"
        ]
        .iter()
        .any(|message| detail.contains(message)),
        "{report}"
    );
    assert_eq!(fs::read(&olean).unwrap(), original);
    workspace.write("formal/Demo.lean", DEMO);

    for options in [
        "moreLeanArgs = [\"-DautoImplicit=false\"]\n",
        "leanOptions = { autoImplicit = false }\n",
        "srcDir = \"source\"\n",
        "defaultTargets = [\n",
    ] {
        workspace.write("formal/lakefile.toml", &format!("{options}{DEP_CONFIG}"));
        workspace.lock();
        assert_refused(
            &workspace.check(),
            "backend_unavailable",
            "requires vendored package sources",
        );
    }
    workspace.write(
        "formal/lakefile.toml",
        &DEP_CONFIG.replace(
            "name = \"Demo\"\n[[require]]",
            "name = \"Demo\"\nroots = [\"Other\"]\n[[require]]",
        ),
    );
    workspace.lock();
    assert_refused(
        &workspace.check(),
        "backend_unavailable",
        "requires vendored package sources",
    );

    workspace.write("formal/lakefile.toml", DEP_CONFIG);
    workspace.lock();
    let alias = lib.join("Alias.olean");
    symlink(&olean, &alias).unwrap();
    assert_refused(
        &workspace.check(),
        "backend_unavailable",
        "requires vendored package sources",
    );
    fs::remove_file(alias).unwrap();
    assert_verified(&workspace.check(), "target", RAT_AXIOMS);

    for revision in [
        format!(r#""rev":"main","inputRev":"{DEP_REV}""#),
        format!(r#""inputRev":"{DEP_REV}""#),
    ] {
        let manifest = MANIFEST.replace(&format!(r#""rev":"{DEP_REV}""#), &revision);
        workspace.write("formal/lake-manifest.json", &manifest);
        workspace.lock();
        assert_refused(
            &workspace.check(),
            "backend_unavailable",
            "requires vendored package sources",
        );
    }
}

#[test]
fn direct_build_refuses_cyclic_imports_and_missing_target() {
    let workspace = Workspace::new();
    let info = workspace.doctor();
    let Some(lean) = local_lean(&info) else {
        return;
    };
    let lib = workspace.package_lib(info["olean_cache_toolchain"].as_str().unwrap());
    compile(lean, &workspace, &lib, "DepLib", "import Std\n");
    workspace.write("formal/lake-manifest.json", MANIFEST);
    workspace.write("formal/lakefile.toml", DEP_CONFIG);
    workspace.write("formal/Demo.lean", "import Helper\n");
    workspace.write("formal/Helper.lean", "import Demo\n");
    workspace.claim("target");
    workspace.lock();
    assert_refused(
        &workspace.check(),
        "domain_violation",
        "cyclic Lean project imports",
    );
    fs::remove_file(workspace.root.join("formal/Demo.lean")).unwrap();
    workspace.lock();
    assert_refused(
        &workspace.check(),
        "domain_violation",
        "target module has no source",
    );
}

#[test]
fn replay_rejects_an_axiom_free_theorem_of_a_different_type() {
    let workspace = Workspace::new();
    let info = workspace.doctor();
    let Some(lean) = local_lean(&info) else {
        return;
    };
    let trusted = workspace.cache.join("trusted");
    let candidate = workspace.cache.join("candidate");
    compile(
        lean,
        &workspace,
        &trusted,
        "PlumbTarget",
        "import Std\nabbrev PlumbChallenge.Target : Prop := (1 : Rat) = 1\n",
    );
    compile(
        lean,
        &workspace,
        &candidate,
        "Solution",
        "theorem plumb_checked : True := True.intro\n",
    );
    workspace.write(
        "VerifyKernel.lean",
        include_str!("../../crates/plumb-io/src/runner/VerifyKernel.lean"),
    );
    let output = Command::new(lean)
        .current_dir(&workspace.root)
        .env_remove("LEAN_PATH")
        .env("PATH", lean.parent().unwrap())
        .args(["--run", "VerifyKernel.lean"])
        .arg(trusted)
        .arg(candidate)
        .output()
        .unwrap();
    let error = String::from_utf8_lossy(&output.stderr);
    assert!(
        !output.status.success()
            && error.contains("theorem type differs from the independent target"),
        "{error}"
    );
}

#[test]
fn replay_typechecks_axiom_free_kernel_declarations() {
    let workspace = Workspace::new();
    let info = workspace.doctor();
    let Some(lean) = local_lean(&info) else {
        return;
    };
    let source = concat!(
        "import Lean.Elab.Command\n",
        include_str!("../../crates/plumb-io/src/runner/VerifyKernel.lean"),
        r#"

abbrev PlumbChallenge.Target : Prop := True

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let invalid : ConstantInfo := .thmInfo {
    name := `plumb_checked, levelParams := [], type := .const `PlumbChallenge.Target [],
    value := .const ``Nat.zero [], all := [`plumb_checked] }
  discard <| liftIO <| verifyChecked env (({} : Std.HashMap Name ConstantInfo).insert `plumb_checked invalid)
"#
    );
    workspace.write("RejectIllTyped.lean", source);
    let output = Command::new(lean)
        .current_dir(&workspace.root)
        .env_remove("LEAN_PATH")
        .arg("RejectIllTyped.lean")
        .output()
        .unwrap();
    let error = String::from_utf8_lossy(&output.stdout);
    assert!(
        !output.status.success()
            && error.contains("while replaying declaration 'plumb_checked'")
            && error.contains("type mismatch"),
        "{error}"
    );
}

#[test]
fn doctor_refuses_unsafe_cache_locations() {
    let workspace = Workspace::new();
    let default = json(
        workspace
            .command()
            .env("PLUMB_LEAN_DISABLE", "1")
            .env_remove("PLUMB_LEAN_OLEAN_CACHE")
            .args(["doctor", "--lean", "--json"])
            .output()
            .unwrap(),
    );
    assert_eq!(default["olean_cache_active"], true, "{default}");
    assert_eq!(
        default["olean_cache"],
        workspace
            .cache
            .with_file_name("private")
            .join("oleans")
            .to_str()
            .unwrap()
    );
    let outside = workspace.cache.parent().unwrap();
    let repo = outside.join("repo");
    fs::create_dir_all(repo.join(".git")).unwrap();
    let alias = outside.join("alias");
    symlink(&workspace.cache, &alias).unwrap();
    let ancestor = outside.join("ancestor");
    symlink(outside, &ancestor).unwrap();
    let info = json(
        workspace
            .command()
            .env("PLUMB_LEAN_DISABLE", "1")
            .env("PLUMB_LEAN_OLEAN_CACHE", ancestor.join("oleans"))
            .args(["doctor", "--lean", "--json"])
            .output()
            .unwrap(),
    );
    assert_eq!(info["olean_cache_active"], true, "{info}");
    let public = outside.join("public");
    fs::create_dir(&public).unwrap();
    fs::set_permissions(&public, fs::Permissions::from_mode(0o755)).unwrap();
    for (path, detail) in [
        (workspace.root.join("oleans"), "overlaps workspace root"),
        (repo.join("oleans"), "inside a git repository"),
        (public, "0700"),
        (alias, "symlinks"),
        (workspace.cache.join("../oleans"), "parent directories"),
    ] {
        let info = json(
            workspace
                .command()
                .env("PLUMB_LEAN_DISABLE", "1")
                .env("PLUMB_LEAN_OLEAN_CACHE", &path)
                .args(["doctor", "--lean", "--json"])
                .output()
                .unwrap(),
        );
        assert_eq!(info["olean_cache_active"], false, "{info}");
        assert!(
            info["olean_cache_detail"]
                .as_str()
                .unwrap()
                .contains(detail),
            "{info}"
        );
    }
}
