use super::RunnerError;
use crate::check::{self, ArtifactStore, Report};
use crate::domain::RefusalReason;
use crate::evaluate::lean::{
    LeanCarrier, LeanEvidence, LeanFailure, LeanGoal, VerifiedLeanProof, lower,
};
use crate::evaluate::linalg::CertificateSession;
use crate::evidence::sha256_hex;
use crate::loader::{lake_manifest, lake_source, load_program, validate_relative};
use crate::stdlib::{STD_ARTIFACT_PREFIX, is_std_module, is_std_source_path};
use crate::syntax::{ast::MethodArg, ir::ResolvedClaim, span::SourceFile};
mod backend;
mod olean_cache;
pub use backend::doctor;
#[cfg(unix)]
pub(super) use backend::validate_cache_path;
use backend::{Backend, cached, discover, exe_name, private_cache, save};
use std::{
    collections::BTreeMap,
    env, fs,
    io::{Read, Write},
    path::{Path, PathBuf},
    process::{Child, Command, ExitStatus, Stdio},
    time::{Duration, Instant},
};
use tempfile::{NamedTempFile, tempdir};

const POLICY: [&str; 3] = ["Classical.choice", "Quot.sound", "propext"];
const DEFAULT_TIMEOUT_SECS: u64 = 120;

fn timeout_duration() -> Duration {
    env::var("PLUMB_LEAN_TIMEOUT_SECS")
        .ok()
        .and_then(|s| s.trim().parse::<u64>().ok())
        .filter(|&secs| secs > 0)
        .map(Duration::from_secs)
        .unwrap_or(Duration::from_secs(DEFAULT_TIMEOUT_SECS))
}

fn rejected(detail: impl ToString) -> LeanFailure {
    LeanFailure::Blocked(RefusalReason::DomainViolation, detail.to_string())
}

fn unavailable(detail: impl ToString) -> LeanFailure {
    LeanFailure::Blocked(RefusalReason::BackendUnavailable, detail.to_string())
}

fn wait_child(child: &mut Child, timeout: Duration) -> Result<ExitStatus, LeanFailure> {
    let deadline = Instant::now() + timeout;
    loop {
        match child.try_wait() {
            Ok(Some(status)) => return Ok(status),
            Ok(None) => {
                let now = Instant::now();
                if now >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(LeanFailure::Timeout(format!(
                        "Lean verification timed out after {timeout:?}"
                    )));
                }
                let remaining = deadline - now;
                std::thread::sleep(remaining.min(Duration::from_millis(25)));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(unavailable(format!("unable to monitor verifier: {e}")));
            }
        }
    }
}

fn run_with_timeout(
    cmd: &mut Command,
    timeout: Duration,
    extra_ro: &[PathBuf],
) -> Result<String, LeanFailure> {
    cmd.stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd
        .spawn()
        .map_err(|e| unavailable(format!("unable to start verifier: {e}")))?;
    let stdout = child.stdout.take();
    let stderr = child.stderr.take();
    let out_reader = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut stream) = stdout {
            let _ = stream.read_to_end(&mut buf);
        }
        buf
    });
    let err_reader = std::thread::spawn(move || {
        let mut buf = Vec::new();
        if let Some(mut stream) = stderr {
            let _ = stream.read_to_end(&mut buf);
        }
        buf
    });
    let status = wait_child(&mut child, timeout)?;
    let stdout = out_reader.join().unwrap_or_default();
    let stderr = err_reader.join().unwrap_or_default();
    if !status.success() {
        let output = [stdout, stderr].concat();
        let mut output = String::from_utf8_lossy(&output).into_owned();
        for dir in extra_ro {
            output = output.replace(dir.to_string_lossy().as_ref(), "<cached Lean library>");
        }
        let excerpt = diagnostic_excerpt(output.as_bytes(), cmd.get_current_dir());
        return Err(rejected(if excerpt.is_empty() {
            REJECTED.to_owned()
        } else {
            format!("{REJECTED}: {excerpt}")
        }));
    }
    String::from_utf8(stdout).map_err(|_| rejected("invalid verifier output"))
}

const REJECTED: &str = "Lean rejected the proof, statement, or axiom policy";
const MAX_EXCERPT_CHARS: usize = 512;

/// The verifier's messages from its first error on, without build traces or the private working
/// directories, capped in length.
fn diagnostic_excerpt(output: &[u8], dir: Option<&Path>) -> String {
    let spellings = |root: PathBuf| {
        let canonical = root.canonicalize().ok();
        std::iter::once(root).chain(canonical)
    };
    // The working directory first, so its files read as relative paths; then any other per-run
    // directory under the system temp root, dropped together with its random name.
    let roots = dir
        .map(Path::to_path_buf)
        .into_iter()
        .flat_map(spellings)
        .map(|root| (root, false))
        .chain(spellings(env::temp_dir()).map(|root| (root, true)));
    let mut text = String::from_utf8_lossy(output).into_owned();
    for (root, random_child) in roots {
        let root = root.to_string_lossy().replace('\\', "/");
        let root = root.trim_end_matches('/');
        if root.is_empty() {
            continue;
        }
        let normalized = text.replace('\\', "/");
        let mut start = 0;
        let mut kept = String::with_capacity(text.len());
        for (at, _) in normalized.match_indices(root) {
            if at < start || !normalized[at + root.len()..].starts_with('/') {
                continue;
            }
            let prefix = &normalized[start..at];
            let prefix = prefix.strip_suffix("//?/").unwrap_or(prefix);
            kept.push_str(&text[start..start + prefix.len()]);
            let mut rest = normalized[at + root.len()..].trim_start_matches('/');
            if random_child {
                let end = rest
                    .find(['/', ' ', ':', '\'', '"', '\n'])
                    .unwrap_or(rest.len());
                rest = rest[end..].trim_start_matches('/');
            }
            start = normalized.len() - rest.len();
        }
        kept.push_str(&text[start..]);
        text = kept;
    }
    let lines: Vec<_> = text
        .lines()
        .filter(|line| !line.trim_start().starts_with("trace:"))
        .collect();
    let first_error = lines.iter().position(|line| line.contains("error"));
    let text = lines[first_error.unwrap_or(0)..]
        .iter()
        .flat_map(|line| line.split_whitespace())
        .collect::<Vec<_>>()
        .join(" ");
    match text.char_indices().nth(MAX_EXCERPT_CHARS) {
        Some((cut, _)) => format!("{}…", &text[..cut]),
        None => text,
    }
}

fn run(cmd: &mut Command) -> Result<String, LeanFailure> {
    run_mounted(cmd, &[])
}

fn run_mounted(cmd: &mut Command, extra_ro: &[PathBuf]) -> Result<String, LeanFailure> {
    run_with_timeout(cmd, timeout_duration(), extra_ro)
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

struct Project<'a> {
    module: String,
    theorem: String,
    files: BTreeMap<String, &'a [u8]>,
}

enum ProjectBuild<'a> {
    Cached(Vec<PathBuf>),
    Direct(Vec<PathBuf>),
    Lake(Option<(&'a Path, PathBuf)>),
}

impl ProjectBuild<'_> {
    fn external_libraries(&self) -> &[PathBuf] {
        match self {
            Self::Cached(libs) | Self::Direct(libs) => libs,
            Self::Lake(_) => &[],
        }
    }
}

fn verify(
    backend: &Backend,
    dir: &Path,
    goal: &LeanGoal,
    body: &str,
    project: Option<&Project<'_>>,
    project_libs: Vec<PathBuf>,
    extra_ro: &[PathBuf],
) -> Result<Vec<String>, LeanFailure> {
    let write = |path: &str, text: &str| fs::write(dir.join(path), text).map_err(unavailable);
    let ty = &goal.proposition;
    let imports: String = goal
        .imports
        .iter()
        .map(|module| format!("import {module}\n"))
        .collect();
    write(
        "PlumbTarget.lean",
        &format!("{imports}abbrev PlumbChallenge.Target : Prop := {ty}\n"),
    )?;
    write(
        "Challenge.lean",
        &format!("{imports}theorem plumb_checked : {ty} := by sorry\n"),
    )?;
    let project_import = project.map_or_else(String::new, |p| format!("import {}\n", p.module));
    write(
        "Solution.lean",
        &format!(
            "{imports}{project_import}theorem plumb_checked : {ty} :=\n  {}\n",
            body.trim().replace('\n', "\n  ")
        ),
    )?;
    write(
        "Verify.lean",
        "import Solution\nimport PlumbTarget\ntheorem plumb_verify : PlumbChallenge.Target := plumb_checked\n#print axioms plumb_verify\n",
    )?;
    let build = dir.join("build");
    fs::create_dir(&build).map_err(unavailable)?;
    let compile = |file: &str, out: &Path, libs: &Path, extra_ro: &[PathBuf]| {
        run_mounted(
            backend
                .command_with_ro_dirs(&backend.lean, dir, true, Some(out), extra_ro)
                .env("LEAN_PATH", libs)
                .arg("-o")
                .arg(out.join(format!("{file}.olean")))
                .arg(format!("{file}.lean")),
            extra_ro,
        )
    };
    if project.is_some() {
        let search = env::join_paths(&project_libs).map_err(unavailable)?;
        compile("Solution", &build, Path::new(&search), extra_ro)?;
    }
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
        let mut comparator = backend.command(backend.lake.as_ref().unwrap(), dir, false, None);
        comparator.arg("comparator");
        if project.is_some() {
            let search = env::join_paths(std::iter::once(&build).chain(&project_libs))
                .map_err(unavailable)?;
            let export = dir.join("solution.ndjson");
            let file = fs::File::create(&export).map_err(unavailable)?;
            // Lake's comparator also compares these kernel primitives to its independent challenge.
            let targets = "plumb_checked propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam";
            let mut child = backend
                .command_with_ro_dirs(
                    &backend.lean.with_file_name(exe_name("leanexport")),
                    dir,
                    true,
                    None,
                    extra_ro,
                )
                .env("LEAN_PATH", search)
                .args(["Solution", "--"])
                .args(targets.split_whitespace())
                .stdin(Stdio::null())
                .stdout(file)
                .stderr(Stdio::null())
                .spawn()
                .map_err(unavailable)?;
            let status = wait_child(&mut child, timeout_duration())?;
            if !status.success() {
                return Err(rejected("Lean declaration export failed"));
            }
            comparator.arg("--solution-from-export").arg(export);
        }
        run(&mut comparator)?;
        if project.is_some() {
            build
        } else {
            dir.join(".lake/build/lib/lean")
        }
    } else {
        if project.is_none() {
            compile("Solution", &build, &build, &[])?;
        }
        build
    };
    let trusted = dir.join("trusted");
    fs::create_dir(&trusted).map_err(unavailable)?;
    compile("PlumbTarget", &trusted, &trusted, &[])?;
    let libraries: Vec<_> = std::iter::once(libs).chain(project_libs).collect();
    let search =
        env::join_paths(std::iter::once(&trusted).chain(&libraries)).map_err(unavailable)?;
    let report = run_mounted(
        backend
            .command_with_ro_dirs(&backend.lean, dir, true, None, extra_ro)
            .env("LEAN_PATH", search)
            .arg("Verify.lean"),
        extra_ro,
    )?;
    let reported = inspect_axioms(&report).map_err(rejected)?;
    write("VerifyKernel.lean", include_str!("VerifyKernel.lean"))?;
    let result = run_mounted(
        backend
            .command_with_ro_dirs(&backend.lean, dir, true, None, extra_ro)
            .args(["--run", "VerifyKernel.lean"])
            .arg(trusted)
            .args(libraries),
        extra_ro,
    )?;
    let mut checked: Vec<_> = result
        .trim()
        .split(',')
        .filter(|a| !a.is_empty())
        .map(str::to_owned)
        .collect();
    checked.sort();
    if checked != reported {
        return Err(rejected(
            "kernel proof dependencies disagree with the axiom report",
        ));
    }
    Ok(checked)
}

fn plan_project<'a>(
    backend: &Backend,
    project: &Project<'_>,
    cache: Option<&'a Path>,
    memo: Option<&Path>,
) -> Result<ProjectBuild<'a>, LeanFailure> {
    let manifest = project
        .files
        .get("lake-manifest.json")
        .map(|bytes| lake_manifest(bytes, "Lake manifest").map_err(rejected))
        .transpose()?;
    if let Some((cache, manifest)) = cache.zip(manifest.as_ref())
        && let Some(deps) = olean_cache::dependencies(cache, backend, project, manifest)
        && olean_cache::supports_direct_compile(backend, project, memo)
    {
        return Ok(ProjectBuild::Direct(deps));
    }
    let warm = cache.map(|cache| (cache, olean_cache::build_key(backend, project)));
    if let Some(libs) = warm
        .as_ref()
        .and_then(|(cache, key)| olean_cache::warm_build(cache, key, &project.module))
    {
        return Ok(ProjectBuild::Cached(libs));
    }
    if manifest.as_ref().is_some_and(|manifest| {
        manifest["packages"]
            .as_array()
            .is_some_and(|packages| packages.iter().any(|package| package["type"] == "git"))
    }) {
        return Err(unavailable(
            "sandboxed Lake requires vendored package sources or a supported configuration with prebuilt dependencies",
        ));
    }
    Ok(ProjectBuild::Lake(warm))
}

fn build_project(
    backend: &Backend,
    dir: &Path,
    project: &Project<'_>,
    plan: ProjectBuild<'_>,
) -> Result<Vec<PathBuf>, LeanFailure> {
    let (dependencies, warm) = match plan {
        ProjectBuild::Cached(libs) => return Ok(libs),
        ProjectBuild::Direct(deps) => (Some(deps), None),
        ProjectBuild::Lake(warm) => (None, warm),
    };
    let project_dir = dir.join("project");
    for (name, bytes) in &project.files {
        validate_relative(name).map_err(rejected)?;
        let dest = project_dir.join(name);
        fs::create_dir_all(dest.parent().unwrap()).map_err(unavailable)?;
        fs::write(dest, bytes).map_err(unavailable)?;
    }
    let dot_lake = project_dir.join(".lake");
    fs::create_dir(&dot_lake).map_err(unavailable)?;
    if let Some(deps) = dependencies {
        let build = olean_cache::compile_project(backend, &project_dir, project, &deps)?;
        return Ok(std::iter::once(build).chain(deps).collect());
    }
    let lake = backend
        .lake
        .as_ref()
        .filter(|lake| lake.is_file())
        .ok_or_else(|| unavailable("Lake is unavailable"))?;
    // Stage dependency resolution too: project configuration is executable Lean.
    let stage = |cmd: &mut Command, args: &[&str]| -> Result<String, LeanFailure> {
        cmd.args(args);
        run(cmd)
    };
    if !project_dir.join("lake-manifest.json").exists() {
        // Lake writes the initial manifest. No challenge or cache lives under this mount.
        stage(
            &mut backend.command(lake, &project_dir, true, Some(&project_dir)),
            &["update"],
        )?;
    }
    stage(
        &mut backend.command(lake, &project_dir, true, Some(&project_dir)),
        &["build", &format!("+{}", project.module)],
    )?;
    let lake_env = stage(
        &mut backend.command(lake, &project_dir, true, None),
        &["env"],
    )?;
    let paths = lake_env
        .lines()
        .find_map(|line| line.strip_prefix("LEAN_PATH="))
        .ok_or_else(|| rejected("Lake did not report LEAN_PATH"))?;
    let mut libs = Vec::new();
    for path in env::split_paths(paths) {
        let p = project_dir.join(path);
        if !p.exists() {
            continue;
        }
        let p = p.canonicalize().map_err(unavailable)?;
        if p.starts_with(&project_dir) {
            libs.push(p);
        }
    }
    if let Some((cache, key)) = warm
        && olean_cache::save_build(cache, &key, &libs).is_some()
        && let Some(saved) = olean_cache::warm_build(cache, &key, &project.module)
    {
        return Ok(saved);
    }
    Ok(libs)
}

pub(super) fn check_program(
    source: &SourceFile,
    modules: &BTreeMap<String, SourceFile>,
    store: &crate::check::MemoryStore,
    root: &Path,
    audit: Option<&check::audit::Audit<'_>>,
    cache: &mut check::ParseCache,
    memo: &CertificateSession,
) -> Report {
    let parsed = match check::ParsedProgram::read(
        std::slice::from_ref(source),
        modules,
        audit.is_some(),
        cache,
    ) {
        Ok(p) => p,
        Err(d) => return check::empty_report(d),
    };
    check_parsed(&parsed, store, root, audit, memo)
}

pub(super) fn check_parsed(
    parsed: &check::ParsedProgram,
    store: &check::MemoryStore,
    root: &Path,
    audit: Option<&check::audit::Audit<'_>>,
    memo: &CertificateSession,
) -> Report {
    let prepared = match parsed.prepare(store, audit) {
        Ok(p) => p,
        Err(d) => return check::empty_report(d),
    };
    check_prepared(
        &prepared,
        store,
        root,
        parsed.entry_name().unwrap_or(""),
        audit,
        memo,
    )
}

pub(super) fn check_prepared(
    prepared: &check::Prepared,
    store: &check::MemoryStore,
    root: &Path,
    entry_name: &str,
    audit: Option<&check::audit::Audit<'_>>,
    memo: &CertificateSession,
) -> Report {
    let mut evidence = LeanEvidence::new();
    let mut backends = BTreeMap::new();
    let mut private = None;
    let mut oleans = None;
    for name in prepared.obligation_order() {
        let Some(claim) = prepared
            .program
            .resolved
            .claims
            .get(name)
            .filter(|c| c.method.name.text == "lean")
        else {
            continue;
        };
        let from_std = prepared
            .program
            .resolved
            .symbol_origins
            .get(name)
            .is_some_and(|(m, _)| {
                is_std_module(m) || (m == "<entry>" && is_std_source_path(entry_name))
            });
        let cache = private
            .get_or_insert_with(|| private_cache(root))
            .as_deref();
        let pin = if let Some(MethodArg::Lake { project, .. }) = &claim.method.arg {
            let namespace = if from_std { STD_ARTIFACT_PREFIX } else { "" };
            store
                .sha256_for_path(&format!("{namespace}{}/lean-toolchain", project.value))
                .and_then(|s| store.bytes(s))
                .map(|v| String::from_utf8_lossy(v).trim().to_owned())
        } else {
            None
        };
        let backend = backends
            .entry(pin.clone())
            .or_insert_with(|| discover(root, cache, pin.as_deref()));
        let result = backend.as_ref().map_err(unavailable).and_then(|b| {
            let goal = lower(&prepared.program, claim).map_err(rejected)?;
            let olean_cache = if matches!(claim.method.arg, Some(MethodArg::Lake { .. })) {
                oleans
                    .get_or_insert_with(|| {
                        let path = olean_cache::location(cache);
                        olean_cache::status(root, path.as_deref(), true).ok()
                    })
                    .as_deref()
            } else {
                None
            };
            verify_claim(b, cache, from_std, claim, &goal, store, olean_cache)
        });
        evidence.insert(name.clone(), result);
    }
    check::check_with_memo(prepared, &evidence, audit, memo)
}

fn verify_claim(
    b: &Backend,
    cache: Option<&Path>,
    from_std: bool,
    claim: &ResolvedClaim,
    goal: &LeanGoal,
    store: &crate::check::MemoryStore,
    olean_cache: Option<&Path>,
) -> Result<VerifiedLeanProof, LeanFailure> {
    if goal.carrier == LeanCarrier::Real {
        return Err(unavailable(
            "Real-valued Lean claims require a trusted prebuilt Mathlib library in PLUMB_LEAN_OLEAN_CACHE",
        ));
    }
    let namespace = if from_std { STD_ARTIFACT_PREFIX } else { "" };
    let missing = || {
        LeanFailure::Blocked(
            RefusalReason::MissingAsset,
            "Lean proof sources are unavailable".into(),
        )
    };
    let project;
    let (sha, body, project) = match &claim.method.arg {
        Some(MethodArg::Str(path) | MethodArg::LeanRefute(path)) => {
            let sha = store
                .sha256_for_path(&format!("{namespace}{}", path.value))
                .ok_or_else(missing)?;
            let bytes = store.bytes(sha).ok_or_else(missing)?;
            let body = std::str::from_utf8(bytes).map_err(|_| rejected("proof must be UTF-8"))?;
            (sha.to_owned(), body.to_owned(), None)
        }
        Some(MethodArg::Lake {
            module,
            project: path,
            theorem,
            ..
        }) => {
            let prefix = format!("{namespace}{}/", path.value);
            let mut files = BTreeMap::new();
            let mut pins = BTreeMap::new();
            for (key, sha) in store.path_pins() {
                if let Some(rel) = key.strip_prefix(&prefix)
                    && lake_source(Path::new(rel))
                {
                    files.insert(rel.to_owned(), store.bytes(sha).ok_or_else(missing)?);
                    pins.insert(rel, sha);
                }
            }
            if files.is_empty() {
                return Err(missing());
            }
            let theorem = theorem.dotted();
            let module = module.dotted();
            let sha = sha256_hex(&serde_json::to_vec(&(&pins, &module, &theorem)).unwrap());
            project = Project {
                module,
                theorem: theorem.clone(),
                files,
            };
            (sha, theorem, Some(&project))
        }
        _ => return Err(missing()),
    };
    // A Lean metaprogram can execute native I/O during elaboration. Without namespace
    // isolation only pass known closed tactic bodies to the compiler.
    if !b.can_sandbox()
        && (project.is_some()
            || !matches!(
                body.trim(),
                "by decide" | "by decide +kernel" | "by rfl" | "rfl" | "by trivial"
            ))
    {
        return Err(unavailable(
            "this proof body requires a sandbox-capable Lean backend",
        ));
    }
    let plan = project
        .map(|project| plan_project(b, project, olean_cache, cache))
        .transpose()?;
    let libs_digest = |libs: &[PathBuf]| {
        olean_cache::digest(libs)
            .map_err(|_| unavailable("cannot fingerprint cached Lean libraries"))
    };
    let memo_key = |olean_libs_digest: &Option<String>| {
        sha256_hex(
            format!(
                "verify:{:?}",
                (
                    &goal.statement_sha256,
                    &goal.dependency_closure_sha256,
                    &sha,
                    &b.identity,
                    &b.version,
                    &b.mode,
                    POLICY,
                    olean_libs_digest,
                )
            )
            .as_bytes(),
        )
    };
    let selected = libs_digest(plan.as_ref().map_or(&[], ProjectBuild::external_libraries))?;
    let axioms = if let Some(a) = cached::<Vec<String>>(cache, &memo_key(&selected))
        .filter(|a| a.iter().all(|v| POLICY.contains(&v.as_str())))
    {
        a
    } else {
        let tmp = tempdir().map_err(unavailable)?;
        let mut dir = tmp.path().to_path_buf();
        if cfg!(target_os = "macos") {
            dir = dir.canonicalize().map_err(unavailable)?;
        }
        let project_libs = project
            .zip(plan)
            .map(|(p, plan)| build_project(b, &dir, p, plan))
            .transpose()?
            .unwrap_or_default();
        let extra_ro: Vec<_> = project_libs
            .iter()
            .filter(|p| !p.starts_with(&dir))
            .cloned()
            .collect();
        let verified = if selected.is_some() {
            selected
        } else {
            libs_digest(&extra_ro)?
        };
        let axioms = verify(b, &dir, goal, &body, project, project_libs, &extra_ro)?;
        if libs_digest(&extra_ro)? != verified {
            return Err(unavailable(
                "cached Lean libraries changed during verification",
            ));
        }
        save(cache, &memo_key(&verified), &axioms);
        axioms
    };
    let refuted = claim
        .method
        .arg
        .as_ref()
        .is_some_and(MethodArg::is_refutation);
    let mut metadata = BTreeMap::from([
        ("statement_sha256".into(), goal.statement_sha256.clone()),
        ("proof_source_sha256".into(), sha),
        ("toolchain".into(), b.version.clone()),
        ("verifier_mode".into(), b.mode.clone()),
        ("axioms".into(), axioms.join(", ")),
    ]);
    if refuted {
        metadata.insert("refutation".into(), "true".into());
    }
    Ok(VerifiedLeanProof {
        theorem: project.map_or_else(|| "plumb_checked".into(), |p| p.theorem.clone()),
        refuted,
        metadata,
    })
}

pub fn goals(file: &Path, claim: Option<&str>) -> Result<Vec<LeanGoal>, RunnerError> {
    let loaded = load_program(file, None, super::default_std_root().as_deref())?;
    let prepared = check::prepare(
        std::slice::from_ref(&loaded.entry_file),
        &loaded.modules,
        &loaded.store,
        None,
    )
    .map_err(|diagnostics| {
        let sources = std::iter::once(loaded.entry_file)
            .chain(loaded.modules.into_values())
            .collect::<Vec<_>>();
        RunnerError::Validation(
            diagnostics
                .iter()
                .map(|d| crate::syntax::diag::render(d, &sources))
                .collect(),
        )
    })?;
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
    let source = SourceFile::new(
        file.display().to_string(),
        fs::read_to_string(file).map_err(|source| RunnerError::IoPath {
            path: file.display().to_string(),
            source,
        })?,
    );
    let parsed = crate::syntax::parser::parse(&source);
    if let Some(diag) = parsed
        .diagnostics
        .iter()
        .find(|d| d.severity == crate::syntax::diag::Severity::Error)
    {
        return Err(RunnerError::Validation(crate::syntax::diag::render(
            diag,
            &[source],
        )));
    }
    let path = parsed
        .module
        .items
        .iter()
        .find_map(|item| match &item.kind {
            crate::syntax::ast::ItemKind::Claim { name, method, .. }
                if name.text == claim && method.name.text == "lean" =>
            {
                match &method.arg {
                    Some(MethodArg::Str(p) | MethodArg::LeanRefute(p))
                        if p.value.ends_with(".lean") =>
                    {
                        Some(p)
                    }
                    _ => None,
                }
            }
            _ => None,
        })
        .ok_or_else(|| {
            RunnerError::Validation(format!(
                "expected a local claim with a .lean sidecar: {claim}"
            ))
        })?;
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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diagnostic_excerpt_removes_windows_style_private_paths() {
        let stage = Path::new(r"C:\Users\physicist\AppData\Local\Temp\.tmpStage");
        let other = env::temp_dir()
            .join(".tmpOther/Verify.lean")
            .to_string_lossy()
            .replace('/', "\\");
        let raw = format!(
            "trace: build\n\\\\?\\{}\\Solution.lean:3:2: error: type mismatch\n  in {other}",
            stage.display(),
        );
        assert_eq!(
            diagnostic_excerpt(raw.as_bytes(), Some(stage)),
            "Solution.lean:3:2: error: type mismatch in Verify.lean"
        );
    }

    #[cfg(unix)]
    #[test]
    fn verifier_failures_reach_the_claim_with_distinct_verdicts() {
        use crate::domain::{
            Disposition, ExecutionState, Outcome, PremiseAdmissibility, UnresolvedReason,
        };
        let source = SourceFile::new(
            "timeouts.plumb",
            "claim weight : 1 == 1 by lean \"proof.lean\"",
        );
        let prepared = check::prepare(
            &[source],
            &BTreeMap::new(),
            &check::MemoryStore::default(),
            None,
        )
        .unwrap();
        let finding = |error| {
            let evidence = BTreeMap::from([("weight".to_string(), Err(error))]);
            check::check_with_lean_evidence(&prepared, &evidence, None)
                .findings
                .remove("weight")
                .unwrap()
        };

        let mut sleeper = Command::new("/bin/sleep");
        sleeper.arg("60");
        let timed_out = finding(run_with_timeout(&mut sleeper, Duration::ZERO, &[]).unwrap_err());
        assert_eq!(timed_out.execution, ExecutionState::Completed);
        assert_eq!(
            timed_out.premise_admissibility,
            PremiseAdmissibility::Unchecked
        );
        assert!(timed_out.measures.is_empty());
        assert!(matches!(
            timed_out.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Unresolved {
                    reason: UnresolvedReason::Timeout,
                    ..
                }
            }
        ));

        let stage = tempdir().unwrap();
        let mut failing = Command::new("/bin/sh");
        failing.current_dir(stage.path()).args([
            "-c",
            "echo Building Solution; echo \"trace: lean $PWD/Solution.lean\"; \
             echo \"$PWD/Solution.lean:3:2: error: type mismatch\"; \
             echo \"  in $(dirname \"$PWD\")/.tmpOther/Verify.lean\" >&2; exit 1",
        ]);
        let rejected = finding(run(&mut failing).unwrap_err());
        let Disposition::Blocked { reason, detail, .. } = &rejected.disposition else {
            panic!("{rejected:?}");
        };
        assert_eq!(*reason, RefusalReason::DomainViolation);
        assert_eq!(
            detail,
            "Lean rejected the proof, statement, or axiom policy: \
             Solution.lean:3:2: error: type mismatch in Verify.lean"
        );

        let mut quiet = Command::new("/bin/sh");
        quiet.args(["-c", "printf 'x%.0s' $(seq 600); exit 1"]);
        let capped = finding(run(&mut quiet).unwrap_err());
        let Disposition::Blocked { detail, .. } = &capped.disposition else {
            panic!("{capped:?}");
        };
        let excerpt = detail
            .strip_prefix("Lean rejected the proof, statement, or axiom policy: ")
            .unwrap();
        assert_eq!(excerpt, format!("{}…", "x".repeat(MAX_EXCERPT_CHARS)));

        let missing = tempdir().unwrap();
        for (mut cmd, expected) in [
            (Command::new("/bin/false"), RefusalReason::DomainViolation),
            (
                Command::new(missing.path().join("absent")),
                RefusalReason::BackendUnavailable,
            ),
        ] {
            let blocked = finding(run(&mut cmd).unwrap_err());
            assert_eq!(blocked.execution, ExecutionState::NotRun);
            assert!(
                matches!(blocked.disposition, Disposition::Blocked { reason, .. } if reason == expected)
            );
        }
    }
}
