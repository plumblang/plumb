use super::RunnerError;
use crate::check::{self, ArtifactStore, Report};
use crate::domain::RefusalReason;
use crate::evaluate::lean::{LeanEvidence, LeanGoal, VerifiedLeanProof, lower};
use crate::evidence::sha256_hex;
use crate::loader::{load_program, validate_relative};
use crate::stdlib::{STD_ARTIFACT_PREFIX, is_std_module, is_std_source_path};
use crate::syntax::{ast::MethodArg, ir::ResolvedClaim, span::SourceFile};
use serde::{Deserialize, Serialize};
use std::{
    collections::BTreeMap,
    env, fs,
    io::Write,
    path::{Path, PathBuf},
    process::Command,
};
use tempfile::{NamedTempFile, tempdir};

const POLICY: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Backend {
    lean: PathBuf,
    lake: Option<PathBuf>,
    bwrap: Option<PathBuf>,
    version: String,
    mode: String,
    identity: String,
}

fn executable(name: &str) -> Option<PathBuf> {
    env::split_paths(&env::var_os("PATH")?)
        .filter(|dir| dir.is_absolute())
        .map(|dir| dir.join(name))
        .find(|path| path.is_file())
}

fn cache_location() -> Option<PathBuf> {
    env::var_os("PLUMB_LEAN_CACHE")
        .map(PathBuf::from)
        .or_else(|| {
            env::var_os("XDG_CACHE_HOME")
                .map(PathBuf::from)
                .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))
                .map(|dir| dir.join("plumb/lean-cache"))
        })
}

fn private_cache(root: &Path) -> Option<PathBuf> {
    use std::os::unix::fs::{DirBuilderExt, MetadataExt};
    let root = root.canonicalize().ok()?;
    let path = cache_location()?;
    if !path.is_absolute() || path.starts_with(&root) {
        return None;
    }
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&path)
        .ok()?;
    let path = path.canonicalize().ok()?;
    if path.ancestors().any(|dir| dir.join(".git").exists())
        || path.starts_with(&root)
        || path.metadata().ok()?.mode() & 0o077 != 0
    {
        return None;
    }
    Some(path)
}

fn cached<T: serde::de::DeserializeOwned>(cache: Option<&Path>, key: &str) -> Option<T> {
    let bytes = fs::read(cache?.join(key)).ok()?;
    crate::domain::json::parse_json_strict(&bytes, "private Lean cache").ok()
}
fn save<T: Serialize>(cache: Option<&Path>, key: &str, value: &T) -> Option<()> {
    let cache = cache?;
    let mut file = NamedTempFile::new_in(cache).ok()?;
    serde_json::to_writer(file.as_file_mut(), value).ok()?;
    file.persist(cache.join(key)).ok()?;
    Some(())
}

fn fingerprint(path: &Path) -> Option<String> {
    use std::os::unix::fs::MetadataExt;
    let real = path.canonicalize().ok()?;
    let m = real.metadata().ok()?;
    Some(format!(
        "{}:{}:{}:{}:{}",
        real.display(),
        m.dev(),
        m.ino(),
        m.ctime(),
        m.ctime_nsec()
    ))
}

fn lean_candidates(root: &Path) -> Result<Vec<PathBuf>, String> {
    if let Some(path) = env::var_os("PLUMB_LEAN_BIN") {
        return Ok(vec![path.into()]);
    }
    let elan = env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")));
    let mut installed = Vec::new();
    let pin = match fs::read_to_string(root.join("lean-toolchain")) {
        Ok(pin) => Some(pin.trim().replace('/', "--").replace(':', "---")),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(e.to_string()),
    };
    if let Some(elan) = &elan
        && let Ok(entries) = fs::read_dir(elan.join("toolchains"))
    {
        for entry in entries.flatten() {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if pin.as_ref().is_some_and(|p| p != &name) {
                continue;
            }
            let version = name
                .rsplit_once("---v")
                .and_then(|(_, v)| {
                    v.split('.')
                        .map(str::parse::<u32>)
                        .collect::<Result<Vec<_>, _>>()
                        .ok()
                })
                .unwrap_or_default();
            installed.push((version, entry.path().join("bin/lean")));
        }
    }
    installed.sort_by(|a, b| b.cmp(a));
    let mut paths: Vec<_> = installed.into_iter().map(|(_, p)| p).collect();
    if pin.is_none() {
        paths.extend(executable("lean"));
        paths.extend(elan.map(|p| p.join("bin/lean")));
    }
    Ok(paths)
}

fn discover(root: &Path, cache: Option<&Path>) -> Result<Backend, String> {
    if env::var("PLUMB_LEAN_DISABLE").as_deref() == Ok("1") {
        return Err("Lean disabled by PLUMB_LEAN_DISABLE".into());
    }
    for candidate in lean_candidates(root)? {
        let Ok(lean) = candidate.canonicalize() else {
            continue;
        };
        // Elan proxies are hardlinks or symlinks and cannot identify a selected compiler for caching.
        let proxy = lean.file_name().is_some_and(|s| s == "elan")
            || candidate.parent().is_some_and(|p| p.ends_with(".elan/bin"));
        let lake = env::var_os("PLUMB_LAKE_BIN")
            .map(PathBuf::from)
            .or_else(|| Some(candidate.with_file_name("lake")).filter(|p| p.exists()))
            .or_else(|| executable("lake"));
        let bwrap = executable("bwrap");
        let key = sha256_hex(
            format!(
                "backend-v2:{:?}",
                (
                    &candidate,
                    fingerprint(&lean),
                    lake.as_deref().and_then(fingerprint),
                    bwrap.as_deref().and_then(fingerprint),
                    lean.parent()
                        .and_then(Path::parent)
                        .and_then(|p| fingerprint(&p.join("lib/lean/libleanshared.so")))
                )
            )
            .as_bytes(),
        );
        if !proxy && let Some(found) = cached(cache, &key) {
            return Ok(found);
        }
        let Ok(out) = Command::new(&candidate)
            .current_dir(root)
            .arg("--version")
            .output()
        else {
            continue;
        };
        let version = String::from_utf8_lossy(&out.stdout).trim().to_owned();
        if !out.status.success() || !version.starts_with("Lean (version 4.") {
            continue;
        }
        let prefix = Command::new(&candidate)
            .current_dir(root)
            .arg("--print-prefix")
            .output()
            .map_err(|e| e.to_string())?;
        if !prefix.status.success() {
            continue;
        }
        let lean = Path::new(String::from_utf8_lossy(&prefix.stdout).trim())
            .join("bin/lean")
            .canonicalize()
            .map_err(|e| e.to_string())?;
        let lake = if env::var_os("PLUMB_LAKE_BIN").is_some() {
            lake
        } else {
            Some(lean.with_file_name("lake")).filter(|p| p.exists())
        };
        let sandbox = bwrap.filter(|b| {
            Command::new(b)
                .args(["--ro-bind", "/", "/", "--unshare-all", "--", "true"])
                .status()
                .is_ok_and(|s| s.success())
        });
        let comparator = sandbox.is_some()
            && lake.as_ref().is_some_and(|l| {
                Command::new(l)
                    .args(["help", "comparator"])
                    .output()
                    .is_ok_and(|o| {
                        o.status.success()
                            && String::from_utf8_lossy(&o.stdout)
                                .contains("--challenge-from-export")
                    })
            });
        let backend = Backend {
            lean,
            lake,
            bwrap: sandbox,
            version,
            mode: if comparator {
                "lake_comparator"
            } else {
                "lean_kernel_check"
            }
            .into(),
            identity: key.clone(),
        };
        if !proxy {
            save(cache, &key, &backend);
        }
        return Ok(backend);
    }
    Err("Install a Lean 4 toolchain with elan or set PLUMB_LEAN_BIN".into())
}

pub fn doctor(root: &Path) -> serde_json::Value {
    let backend = discover(root, None);
    serde_json::json!({"available":backend.is_ok(),"backend":backend.as_ref().ok(),"detail":backend.as_ref().err(),"elan":executable("elan").or_else(||env::var_os("HOME").map(|h|PathBuf::from(h).join(".elan/bin/elan")).filter(|p|p.is_file())),"cache":cache_location()})
}

impl Backend {
    fn command(&self, exe: &Path, dir: &Path, sandbox: bool, writable: Option<&Path>) -> Command {
        let bin = self.lean.parent().unwrap();
        let path = env::join_paths([bin, Path::new("/usr/bin"), Path::new("/bin")]).unwrap();
        let mut cmd = if sandbox && let Some(b) = &self.bwrap {
            let mut c = Command::new(b);
            c.args([
                "--unshare-all",
                "--die-with-parent",
                "--new-session",
                "--ro-bind",
                "/",
                "/",
                "--tmpfs",
                "/home",
                "--tmpfs",
                "/root",
                "--tmpfs",
                "/run",
                "--tmpfs",
                "/tmp",
                "--dev",
                "/dev",
                "--proc",
                "/proc",
                "--ro-bind",
            ])
            .arg(bin.parent().unwrap())
            .arg(bin.parent().unwrap())
            .arg("--ro-bind")
            .arg(dir)
            .arg(dir);
            if let Some(w) = writable {
                c.arg("--bind").arg(w).arg(w);
            }
            c.arg("--chdir").arg(dir).arg("--").arg(exe);
            c
        } else {
            Command::new(exe)
        };
        cmd.current_dir(dir)
            .env_clear()
            .env("PATH", path)
            .env("HOME", "/tmp")
            .env("LANG", "C.UTF-8");
        cmd
    }
}

fn run(cmd: &mut Command) -> Result<String, String> {
    let out = cmd
        .output()
        .map_err(|e| format!("unable to start verifier: {e}"))?;
    if !out.status.success() {
        return Err("Lean rejected the proof, statement, or axiom policy".into());
    }
    String::from_utf8(out.stdout).map_err(|_| "invalid verifier output".into())
}

fn inspect_axioms(output: &str) -> Result<Vec<String>, String> {
    let text = output.trim();
    let axioms = if text == "'plumb_verify' does not depend on any axioms" {
        Vec::new()
    } else {
        text.strip_prefix("'plumb_verify' depends on axioms: [")
            .and_then(|s| s.strip_suffix(']'))
            .ok_or("unrecognized axiom report")?
            .split(',')
            .map(|s| s.trim().to_owned())
            .collect()
    };
    if axioms.iter().any(|a| !POLICY.contains(&a.as_str())) {
        return Err("proof depends on a forbidden axiom".into());
    }
    let mut axioms = axioms;
    axioms.sort();
    axioms.dedup();
    Ok(axioms)
}

fn verify(backend: &Backend, goal: &LeanGoal, body: &str) -> Result<Vec<String>, String> {
    // A Lean metaprogram can execute native I/O during elaboration. Without namespace
    // isolation only pass known closed tactic bodies to the compiler.
    if backend.bwrap.is_none()
        && !matches!(
            body.trim(),
            "by decide" | "by decide +kernel" | "by rfl" | "rfl" | "by trivial"
        )
    {
        return Err("this proof body requires a sandbox-capable Lean backend".into());
    }
    let tmp = tempdir().map_err(|e| e.to_string())?;
    let dir = tmp.path();
    let write = |path: &str, text: &str| fs::write(dir.join(path), text).map_err(|e| e.to_string());
    let ty = &goal.proposition;
    write(
        "PlumbTarget.lean",
        &format!("import Std\nabbrev PlumbChallenge.Target : Prop := {ty}\n"),
    )?;
    write(
        "Challenge.lean",
        &format!("import Std\ntheorem plumb_checked : {ty} := by sorry\n"),
    )?;
    write(
        "Solution.lean",
        &format!(
            "import Std\ntheorem plumb_checked : {ty} :=\n  {}\n",
            body.trim().replace('\n', "\n  ")
        ),
    )?;
    write(
        "Verify.lean",
        "import Solution\nimport PlumbTarget\ntheorem plumb_verify : PlumbChallenge.Target := plumb_checked\n#print axioms plumb_verify\n",
    )?;
    let build = dir.join("build");
    fs::create_dir(&build).map_err(|e| e.to_string())?;
    let compile = |file: &str, out: &Path, libs: &Path| {
        run(backend
            .command(&backend.lean, dir, true, Some(out))
            .env("LEAN_PATH", libs)
            .arg("-o")
            .arg(out.join(format!("{file}.olean")))
            .arg(format!("{file}.lean")))
    };
    let libs = if backend.mode == "lake_comparator" {
        write(
            "lakefile.toml",
            "name = \"plumb\"\n[[lean_lib]]\nname = \"Challenge\"\n[[lean_lib]]\nname = \"Solution\"\n",
        )?;
        write(
            "lake-manifest.json",
            r#"{"version":"1.3.0","packagesDir":".lake/packages","packages":[],"name":"plumb","lakeDir":".lake","fixedToolchain":false}"#,
        )?;
        write("comparator.json",&serde_json::json!({"challenge_module":"Challenge","solution_module":"Solution","theorem_names":["plumb_checked"],"permitted_axioms":POLICY}).to_string())?;
        run(backend
            .command(backend.lake.as_ref().unwrap(), dir, false, None)
            .arg("comparator"))?;
        dir.join(".lake/build/lib/lean")
    } else {
        compile("Solution", &build, &build)?;
        build
    };
    let trusted = dir.join("trusted");
    fs::create_dir(&trusted).map_err(|e| e.to_string())?;
    compile("PlumbTarget", &trusted, &trusted)?;
    let search = env::join_paths([trusted, libs]).map_err(|e| e.to_string())?;
    let report = run(backend
        .command(&backend.lean, dir, true, None)
        .env("LEAN_PATH", search)
        .arg("Verify.lean"))?;
    inspect_axioms(&report)
}

pub(super) fn check_program(
    source: &SourceFile,
    modules: &BTreeMap<String, SourceFile>,
    store: &crate::check::MemoryStore,
    root: &Path,
    audit: Option<&check::audit::Audit<'_>>,
) -> Report {
    let prepared = match check::prepare(std::slice::from_ref(source), modules, store, audit) {
        Ok(p) => p,
        Err(d) => return check::empty_report(d),
    };
    let mut evidence = LeanEvidence::new();
    let mut backend = None;
    for name in check::obligation_plan(&prepared.program).0 {
        let Some(claim) = prepared
            .program
            .resolved
            .claims
            .get(&name)
            .filter(|c| c.method.name.text == "lean")
        else {
            continue;
        };
        let from_std = prepared
            .program
            .resolved
            .symbol_origins
            .get(&name)
            .is_some_and(|(m, _)| {
                is_std_module(m) || (m == "<entry>" && is_std_source_path(&source.name))
            });
        let (cache, backend) = backend.get_or_insert_with(|| {
            let cache = private_cache(root);
            let b = discover(root, cache.as_deref());
            (cache, b)
        });
        let result = backend
            .as_ref()
            .map_err(|e| (RefusalReason::BackendUnavailable, e.clone()))
            .and_then(|b| {
                let goal = lower(&prepared.program, claim)
                    .map_err(|e| (RefusalReason::DomainViolation, e))?;
                verify_claim(b, cache.as_deref(), from_std, claim, &goal, store)
            });
        evidence.insert(name, result);
    }
    check::check_with_lean_evidence(prepared, &evidence, audit)
}

fn verify_claim(
    b: &Backend,
    cache: Option<&Path>,
    from_std: bool,
    claim: &ResolvedClaim,
    goal: &LeanGoal,
    store: &crate::check::MemoryStore,
) -> Result<VerifiedLeanProof, (RefusalReason, String)> {
    let Some(MethodArg::Str(path)) = &claim.method.arg else {
        return Err((
            RefusalReason::DomainViolation,
            "expected a proof path".into(),
        ));
    };
    let key = if from_std {
        format!("{STD_ARTIFACT_PREFIX}{}", path.value)
    } else {
        path.value.clone()
    };
    let Some((sha, bytes)) = store
        .sha256_for_path(&key)
        .and_then(|sha| Some((sha, store.bytes(sha)?)))
    else {
        return Err((
            RefusalReason::MissingAsset,
            format!("missing Lean source {}", path.value),
        ));
    };
    let body = std::str::from_utf8(bytes).map_err(|_| {
        (
            RefusalReason::DomainViolation,
            "proof source must be UTF-8".into(),
        )
    })?;
    let key = sha256_hex(
        format!(
            "verify-v1:{:?}",
            (
                &goal.statement_sha256,
                &goal.dependency_closure_sha256,
                sha,
                &b.identity,
                &b.version,
                &b.mode,
                POLICY
            )
        )
        .as_bytes(),
    );
    let axioms = if let Some(a) = cached::<Vec<String>>(cache, &key)
        .filter(|a| a.iter().all(|v| POLICY.contains(&v.as_str())))
    {
        a
    } else {
        let axioms = verify(b, goal, body).map_err(|e| (RefusalReason::DomainViolation, e))?;
        save(cache, &key, &axioms);
        axioms
    };
    Ok(VerifiedLeanProof {
        theorem: claim.name.clone(),
        metadata: BTreeMap::from([
            ("statement_sha256".into(), goal.statement_sha256.clone()),
            ("proof_source_sha256".into(), sha.to_owned()),
            ("toolchain".into(), b.version.clone()),
            ("verifier_mode".into(), b.mode.clone()),
            ("axioms".into(), axioms.join(", ")),
        ]),
    })
}

pub fn goals(file: &Path, claim: Option<&str>) -> Result<Vec<LeanGoal>, RunnerError> {
    let loaded = load_program(file, None, super::default_std_root().as_deref())?;
    let prepared = check::prepare(&[loaded.entry_file], &loaded.modules, &loaded.store, None)
        .map_err(|d| RunnerError::Validation(format!("{d:?}")))?;
    let names = claim.map(|c| vec![c.to_owned()]).unwrap_or_else(|| {
        prepared
            .program
            .resolved
            .entry_obligations
            .iter()
            .filter(|n| prepared.program.resolved.claims.contains_key(*n))
            .cloned()
            .collect()
    });
    names
        .iter()
        .map(|name| {
            let c = prepared
                .program
                .resolved
                .claims
                .get(name)
                .ok_or_else(|| RunnerError::Validation(format!("unknown claim {name}")))?;
            lower(&prepared.program, c).map_err(RunnerError::Validation)
        })
        .collect()
}

pub fn init(file: &Path, claim: &str, force: bool) -> Result<PathBuf, RunnerError> {
    let loaded = load_program(file, None, super::default_std_root().as_deref())?;
    let prepared = check::prepare(&[loaded.entry_file], &loaded.modules, &loaded.store, None)
        .map_err(|d| RunnerError::Validation(format!("{d:?}")))?;
    let c = prepared
        .program
        .resolved
        .claims
        .get(claim)
        .filter(|c| c.span.file.0 == 0 && c.method.name.text == "lean")
        .ok_or_else(|| RunnerError::Validation(format!("expected a local Lean claim {claim}")))?;
    lower(&prepared.program, c).map_err(RunnerError::Validation)?;
    let Some(MethodArg::Str(path)) = &c.method.arg else {
        return Err(RunnerError::Validation("expected a sidecar path".into()));
    };
    validate_relative(&path.value)?;
    let root = crate::loader::find_workspace_root_for_file(file)?;
    let dest = root.join(&path.value);
    let parent = dest.parent().unwrap();
    let mut walk = root.clone();
    for part in parent.strip_prefix(&root).unwrap().components() {
        walk.push(part);
        if !walk.exists() {
            fs::create_dir(&walk)?;
        }
        if walk.canonicalize()? != walk {
            return Err(RunnerError::Validation("redirected proof path".into()));
        }
    }
    let mut starter = NamedTempFile::new_in(parent)?;
    writeln!(starter, "by decide +kernel")?;
    let result = if force {
        starter.persist(&dest)
    } else {
        starter.persist_noclobber(&dest)
    };
    result.map_err(|e| RunnerError::Validation(format!("{}: {}", dest.display(), e.error)))?;
    Ok(dest)
}
