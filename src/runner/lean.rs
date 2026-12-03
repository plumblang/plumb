use super::RunnerError;
use crate::check::{self, ArtifactStore, Report};
use crate::domain::RefusalReason;
use crate::evaluate::lean::{
    LeanCarrier, LeanEvidence, LeanFailure, LeanGoal, VerifiedLeanProof, lower,
};
use crate::evaluate::linalg::CertificateSession;
use crate::evidence::sha256_hex;
use crate::loader::{load_program, validate_relative};
use crate::stdlib::{STD_ARTIFACT_PREFIX, is_std_module, is_std_source_path};
use crate::syntax::{ast::MethodArg, ir::ResolvedClaim, span::SourceFile};
mod backend;
pub use backend::doctor;
#[cfg(unix)]
pub(super) use backend::validate_cache_path;
use backend::{Backend, cached, discover, private_cache, save, snapshot_lake_cache};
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
    stage: Option<&Path>,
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
        let excerpt = diagnostic_excerpt(&[stdout, stderr].concat(), cmd.get_current_dir(), stage);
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
fn diagnostic_excerpt(output: &[u8], dir: Option<&Path>, stage: Option<&Path>) -> String {
    let spellings = |root: PathBuf| {
        let canonical = root.canonicalize().ok();
        std::iter::once(root).chain(canonical)
    };
    // Lake runs in a subdirectory of the stage and can print paths elsewhere in it.
    let roots = dir
        .into_iter()
        .chain(stage)
        .map(Path::to_path_buf)
        .flat_map(spellings)
        .map(|root| (root, false))
        .chain(spellings(env::temp_dir()).map(|root| (root, true)));
    let mut text = String::from_utf8_lossy(output).into_owned();
    for (root, random_child) in roots {
        let root = root.to_string_lossy();
        let root = root.trim_end_matches('/');
        if root.is_empty() {
            continue;
        }
        let mut rest = text.as_str();
        let mut kept = String::with_capacity(text.len());
        while let Some(at) = rest.find(root) {
            kept.push_str(&rest[..at]);
            rest = rest[at + root.len()..].trim_start_matches('/');
            if random_child {
                let end = rest
                    .find(['/', ' ', ':', '\'', '"', '\n'])
                    .unwrap_or(rest.len());
                rest = rest[end..].trim_start_matches('/');
            }
        }
        kept.push_str(rest);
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

fn run(cmd: &mut Command, stage: &Path) -> Result<String, LeanFailure> {
    run_with_timeout(cmd, timeout_duration(), Some(stage))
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
    relative: &'a str,
    local: Option<PathBuf>,
    module: String,
    theorem: String,
    files: BTreeMap<String, &'a [u8]>,
}

fn leading_lean_code(mut source: &str) -> &str {
    loop {
        source = source.trim_start();
        if let Some(comment) = source.strip_prefix("--") {
            source = comment.split_once('\n').map_or("", |(_, rest)| rest);
        } else if let Some(mut comment) = source.strip_prefix("/-") {
            let mut depth = 1;
            while depth > 0 {
                let Some(end) = comment.find(['/', '-']) else {
                    return source;
                };
                comment = &comment[end..];
                if let Some(rest) = comment.strip_prefix("/-") {
                    depth += 1;
                    comment = rest;
                } else if let Some(rest) = comment.strip_prefix("-/") {
                    depth -= 1;
                    comment = rest;
                } else {
                    comment = &comment[1..];
                }
            }
            source = comment;
        } else {
            return source;
        }
    }
}

fn is_lean_module(source: &str) -> bool {
    let code = leading_lean_code(source);
    match code.split_whitespace().next() {
        Some("import" | "public" | "prelude" | "module") => true,
        Some("by") => false,
        _ => code.lines().any(|line| {
            let mut words = line
                .split(|c: char| c.is_whitespace() || matches!(c, ':' | '('))
                .filter(|word| !word.is_empty());
            matches!(words.next(), Some("theorem" | "lemma" | "def"))
                && words.next() == Some("plumb_checked")
        }),
    }
}

fn record_lake_packages(metadata: &mut BTreeMap<String, String>, manifest: &[u8]) {
    let Ok(manifest) =
        crate::domain::json::parse_json_strict::<serde_json::Value>(manifest, "Lake manifest")
    else {
        return;
    };
    let Some(packages) = manifest["packages"].as_array() else {
        return;
    };
    let mut packages: Vec<_> = packages
        .iter()
        .filter_map(|pkg| {
            let name = pkg["name"].as_str().filter(|s| !s.is_empty())?;
            Some(match pkg["rev"].as_str().filter(|s| !s.is_empty()) {
                Some(rev) => format!("{name}@{rev}"),
                None => name.to_owned(),
            })
        })
        .collect();
    packages.sort();
    packages.dedup();
    if !packages.is_empty() {
        metadata.insert("lake_packages".into(), packages.join(", "));
    }
}

fn verify(
    backend: &Backend,
    goal: &LeanGoal,
    body: &str,
    project: Option<&Project<'_>>,
    cache: Option<&Path>,
    metadata: &mut BTreeMap<String, String>,
) -> Result<Vec<String>, LeanFailure> {
    let tmp = cache
        .filter(|_| project.is_some())
        .and_then(|path| tempfile::tempdir_in(path).ok())
        .map_or_else(tempdir, Ok)
        .map_err(unavailable)?;
    let dir = &tmp.path().canonicalize().map_err(unavailable)?;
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
    let solution = if project.is_none() && is_lean_module(body) {
        body.to_owned()
    } else {
        format!(
            "{imports}{project_import}theorem plumb_checked : {ty} :=\n  {}\n",
            body.trim().replace('\n', "\n  ")
        )
    };
    write("Solution.lean", &solution)?;
    write(
        "Verify.lean",
        "import Solution\nimport PlumbTarget\ntheorem plumb_verify : PlumbChallenge.Target := plumb_checked\n#print axioms plumb_verify\n",
    )?;
    let build = dir.join("build");
    fs::create_dir(&build).map_err(unavailable)?;
    let compile = |file: &str, out: &Path, libs: &Path| {
        run(
            backend
                .command(&backend.lean, dir, true, Some(out))
                .env("LEAN_PATH", libs)
                .arg("-o")
                .arg(out.join(format!("{file}.olean")))
                .arg(format!("{file}.lean")),
            dir,
        )
    };
    let mut project_libs = Vec::new();
    if let Some(project) = project {
        project_libs = build_project(backend, dir, project, metadata)?;
        let search = env::join_paths(&project_libs).map_err(unavailable)?;
        compile("Solution", &build, Path::new(&search))?;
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
                .command(&backend.lean.with_file_name("leanexport"), dir, true, None)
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
        run(&mut comparator, dir)?;
        if project.is_some() {
            build
        } else {
            dir.join(".lake/build/lib/lean")
        }
    } else {
        if project.is_none() {
            compile("Solution", &build, &build)?;
        }
        build
    };
    let trusted = dir.join("trusted");
    fs::create_dir(&trusted).map_err(unavailable)?;
    compile("PlumbTarget", &trusted, &trusted)?;
    let libraries: Vec<_> = std::iter::once(libs).chain(project_libs).collect();
    let search =
        env::join_paths(std::iter::once(&trusted).chain(&libraries)).map_err(unavailable)?;
    let report = run(
        backend
            .command(&backend.lean, dir, true, None)
            .env("LEAN_PATH", search)
            .arg("Verify.lean"),
        dir,
    )?;
    let reported = inspect_axioms(&report).map_err(rejected)?;
    write("VerifyKernel.lean", include_str!("VerifyKernel.lean"))?;
    let result = run(
        backend
            .command(&backend.lean, dir, true, None)
            .args(["--run", "VerifyKernel.lean"])
            .arg(trusted)
            .args(libraries),
        dir,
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

impl Project<'_> {
    fn build_hint(&self, detail: &str) -> String {
        format!(
            "{detail}\nRun `lake build` in {} with the installed Lean toolchain, then re-run `plumb check`.",
            self.relative
        )
    }
}

fn build_project(
    backend: &Backend,
    dir: &Path,
    project: &Project<'_>,
    metadata: &mut BTreeMap<String, String>,
) -> Result<Vec<PathBuf>, LeanFailure> {
    let lake = backend
        .lake
        .as_ref()
        .ok_or_else(|| unavailable("Lake is unavailable"))?;
    let project_dir = dir.join("project");
    for (name, bytes) in &project.files {
        validate_relative(name).map_err(rejected)?;
        let dest = project_dir.join(name);
        fs::create_dir_all(dest.parent().unwrap()).map_err(unavailable)?;
        fs::write(dest, bytes).map_err(unavailable)?;
    }
    let dot_lake = project_dir.join(".lake");
    fs::create_dir(&dot_lake).map_err(unavailable)?;
    if let Some(local) = &project.local {
        snapshot_lake_cache(&local.join(".lake"), &dot_lake).map_err(|error| {
            let detail = diagnostic_excerpt(error.as_bytes(), Some(&project_dir), Some(dir));
            unavailable(format!(
                "Could not copy the Lake cache for {}: {detail}. Check permissions on its .lake directory and free disk space, then re-run `plumb check`.",
                project.relative
            ))
        })?;
    }
    // Lake can create its initial manifest in the private project if one was not supplied.
    run(
        backend
            .command(lake, &project_dir, true, Some(&project_dir))
            .args(["build", &format!("+{}", project.module)]),
        dir,
    )
    .map_err(|failure| match failure {
        LeanFailure::Blocked(reason, detail) => {
            LeanFailure::Blocked(reason, project.build_hint(&detail))
        }
        LeanFailure::Timeout(detail) => LeanFailure::Timeout(project.build_hint(&detail)),
    })?;
    let manifest = project_dir.join("lake-manifest.json");
    if let Some(bytes) = project.files.get("lake-manifest.json") {
        record_lake_packages(metadata, bytes);
    } else if manifest
        .symlink_metadata()
        .is_ok_and(|m| m.is_file() && m.len() <= 1_000_000)
        && let Ok(bytes) = fs::read(manifest)
    {
        record_lake_packages(metadata, &bytes);
    }
    let paths = run(
        backend
            .command(lake, &project_dir, true, Some(&project_dir))
            .args(["env", "printenv", "LEAN_PATH"]),
        dir,
    )?;
    let mut libs = Vec::new();
    for path in env::split_paths(paths.trim()) {
        let p = project_dir.join(path);
        if !p.exists() {
            continue;
        }
        let p = p.canonicalize().map_err(unavailable)?;
        if p.starts_with(&project_dir) {
            libs.push(p);
        }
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
            verify_claim(b, cache, root, from_std, claim, &goal, store)
        });
        evidence.insert(name.clone(), result);
    }
    check::check_with_memo(prepared, &evidence, audit, memo)
}

fn verify_claim(
    b: &Backend,
    cache: Option<&Path>,
    root: &Path,
    from_std: bool,
    claim: &ResolvedClaim,
    goal: &LeanGoal,
    store: &crate::check::MemoryStore,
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
        Some(MethodArg::Str(path)) => {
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
        }) => {
            validate_relative(&path.value).map_err(rejected)?;
            let prefix = format!("{namespace}{}/", path.value);
            let mut files = BTreeMap::new();
            let mut pins = BTreeMap::new();
            for (key, sha) in store.path_pins() {
                if let Some(rel) = key.strip_prefix(&prefix)
                    && !rel.split('/').any(|part| part == ".lake")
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
                relative: &path.value,
                local: (!from_std).then(|| root.join(&path.value)),
                module,
                theorem: theorem.clone(),
                files,
            };
            (sha, theorem, Some(&project))
        }
        _ => return Err(missing()),
    };
    if project.is_some() && b.lake.as_ref().is_none_or(|lake| !lake.is_file()) {
        return Err(unavailable(
            "Install Lake with your Lean toolchain, then run `plumb doctor --lean`.",
        ));
    }
    // A Lean metaprogram can execute native I/O during elaboration. Without namespace
    // isolation only pass known closed tactic bodies to the compiler.
    let sandboxed = b.bwrap.is_some()
        || b.namespace.is_some()
        || (cfg!(target_os = "macos") && Path::new("/usr/bin/sandbox-exec").is_file());
    let body = if sandboxed {
        body.as_str()
    } else {
        leading_lean_code(&body).trim_end()
    };
    if !sandboxed
        && (project.is_some()
            || !matches!(
                body,
                "by decide" | "by decide +kernel" | "by rfl" | "rfl" | "by trivial"
            ))
    {
        return Err(unavailable(
            "this proof body requires a sandbox-capable Lean backend",
        ));
    }
    let mut metadata = BTreeMap::from([
        ("statement_sha256".into(), goal.statement_sha256.clone()),
        ("proof_source_sha256".into(), sha.clone()),
        ("toolchain".into(), b.version.clone()),
        ("verifier_mode".into(), b.mode.clone()),
    ]);
    if let Some(pin) = project
        .and_then(|p| p.files.get("lean-toolchain"))
        .map(|bytes| String::from_utf8_lossy(bytes).trim().to_owned())
        .filter(|pin| !pin.is_empty())
    {
        metadata.insert("declared_toolchain".into(), pin);
    }
    // Local Lake dependencies and build products can change independently of Plumb's source pins.
    let proof_cache = cache.filter(|_| project.is_none());
    let key = sha256_hex(
        format!(
            "verify:{:?}",
            (
                &goal.statement_sha256,
                &goal.dependency_closure_sha256,
                &sha,
                &b.identity,
                &b.version,
                &b.mode,
                POLICY
            )
        )
        .as_bytes(),
    );
    let axioms = if let Some(a) = cached::<Vec<String>>(proof_cache, &key)
        .filter(|a| a.iter().all(|v| POLICY.contains(&v.as_str())))
    {
        a
    } else {
        let axioms =
            verify(b, goal, body, project, cache, &mut metadata).map_err(
                |failure| match failure {
                    LeanFailure::Blocked(RefusalReason::DomainViolation, detail)
                        if !detail.contains('\n') =>
                    {
                        rejected(format!(
                            "{detail}\nSee the target with `plumb lean goal <file> --claim {}`.",
                            goal.claim
                        ))
                    }
                    failure => failure,
                },
            )?;
        save(proof_cache, &key, &axioms);
        axioms
    };
    metadata.insert("axioms".into(), axioms.join(", "));
    Ok(VerifiedLeanProof {
        theorem: project.map_or_else(|| "plumb_checked".into(), |p| p.theorem.clone()),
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
                    Some(MethodArg::Str(p)) if p.value.ends_with(".lean") => Some(p),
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
    if let Ok(goals) = goals(file, Some(claim))
        && let Some(goal) = goals.first()
    {
        writeln!(starter, "-- Target: {}", goal.proposition)?;
    }
    writeln!(starter, "by decide +kernel")?;
    let result = if force {
        starter.persist(&dest)
    } else {
        starter.persist_noclobber(&dest)
    };
    result.map_err(|e| RunnerError::Validation(format!("{}: {}", dest.display(), e.error)))?;
    Ok(dest)
}

#[cfg(all(test, unix))]
mod tests {
    use super::*;

    #[test]
    fn lake_package_provenance_tolerates_new_fields_and_partial_entries() {
        let mut metadata = BTreeMap::new();
        record_lake_packages(
            &mut metadata,
            br#"{"packages":[{"name":"physlib","rev":"xyz","extra":true},
                {"name":"mathlib","rev":"abc"},{"name":"path_dep"},{"rev":"unnamed"},null]}"#,
        );
        assert_eq!(
            metadata["lake_packages"],
            "mathlib@abc, path_dep, physlib@xyz"
        );
        for malformed in [
            b"{".as_slice(),
            br#"{"packages":{}}"#,
            br#"{"packages":[],"packages":[{"name":"duplicate"}]}"#,
        ] {
            let mut metadata = BTreeMap::new();
            record_lake_packages(&mut metadata, malformed);
            assert!(metadata.is_empty());
        }
    }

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
        let timed_out = finding(run_with_timeout(&mut sleeper, Duration::ZERO, None).unwrap_err());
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
        let rejected = finding(run(&mut failing, stage.path()).unwrap_err());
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
        let capped = finding(run(&mut quiet, stage.path()).unwrap_err());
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
            let blocked = finding(run(&mut cmd, stage.path()).unwrap_err());
            assert_eq!(blocked.execution, ExecutionState::NotRun);
            assert!(
                matches!(blocked.disposition, Disposition::Blocked { reason, .. } if reason == expected)
            );
        }
    }

    #[test]
    fn diagnostics_hide_the_private_lake_stage_outside_the_system_temp_dir() {
        let stage = Path::new("/home/physicist/.cache/plumb/lean-cache/.tmpExample");
        let project = stage.join("project");
        let output = format!(
            "error: {}/Demo.lean:1:0: failed to import {}/build/Dependency.olean",
            project.display(),
            stage.display()
        );
        assert_eq!(
            diagnostic_excerpt(output.as_bytes(), Some(&project), Some(stage)),
            "error: Demo.lean:1:0: failed to import build/Dependency.olean"
        );
    }
}
