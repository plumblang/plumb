use super::RunnerError;
use crate::check::{self, ArtifactStore, Report};
use crate::domain::{RefusalReason, UnresolvedReason};
use crate::evaluate::lean::{
    LeanCarrier, LeanEvidence, LeanFailure, LeanGoal, LoweringError, VerifiedLeanProof, lower,
    lower_checked,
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
use backend::{Backend, cached, discover, exe_name, private_cache, save, snapshot_lake_cache};
use std::{
    collections::{BTreeMap, BTreeSet},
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
                    return Err(LeanFailure::Unresolved(
                        UnresolvedReason::Timeout,
                        format!("Lean verification timed out after {timeout:?}"),
                    ));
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
        let mut variants = Vec::with_capacity(2);
        if let Ok(canonical) = root.canonicalize() {
            variants.push(canonical);
        }
        variants.push(root);
        variants.sort_by_key(|a| std::cmp::Reverse(a.as_os_str().len()));
        variants.dedup();
        variants
    };
    // The working directory first, so its files read as relative paths; then any other per-run
    // directory under the system temp root, dropped together with its random name.
    let roots = dir
        .map(Path::to_path_buf)
        .into_iter()
        .flat_map(spellings)
        .map(|root| (root, false))
        .chain(
            spellings(env::temp_dir())
                .into_iter()
                .map(|root| (root, true)),
        );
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
            if at > 0
                && !prefix.ends_with("//?/")
                && normalized.as_bytes()[at - 1].is_ascii_alphanumeric()
            {
                continue;
            }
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
    relative: &'a str,
    root: Option<PathBuf>,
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
            let revision = pkg["rev"].as_str().or_else(|| pkg["inputRev"].as_str());
            Some(match revision.filter(|s| !s.is_empty()) {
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

enum ProjectBuild<'a> {
    Cached(olean_cache::CachedBuild),
    Existing(Vec<PathBuf>),
    Direct(Vec<PathBuf>),
    Lake(Option<(&'a Path, PathBuf)>),
}

impl ProjectBuild<'_> {
    fn external_libraries(&self) -> &[PathBuf] {
        match self {
            Self::Cached(build) => &build.libraries,
            Self::Existing(libs) | Self::Direct(libs) => libs,
            Self::Lake(_) => &[],
        }
    }
}

struct ProofLibraries<'a> {
    project: Vec<PathBuf>,
    target: &'a [PathBuf],
    read_only: &'a [PathBuf],
}

fn verify(
    backend: &Backend,
    dir: &Path,
    goal: &LeanGoal,
    body: &str,
    project: Option<&Project<'_>>,
    libraries: ProofLibraries<'_>,
    cache: Option<&Path>,
) -> Result<Vec<String>, LeanFailure> {
    let ProofLibraries {
        project: project_libs,
        target,
        read_only: extra_ro,
    } = libraries;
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
    let full_module = project.is_none() && is_lean_module(body);
    let solution = if full_module {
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
        "import PlumbTarget\nimport Solution\ntheorem plumb_verify : PlumbChallenge.Target := plumb_checked\n#print axioms plumb_verify\n",
    )?;
    let build = dir.join("build");
    fs::create_dir(&build).map_err(unavailable)?;
    let compile = |file: &str, out: &Path, search: &std::ffi::OsStr, extra_ro: &[PathBuf]| {
        run_mounted(
            backend
                .command_with_ro_dirs(&backend.lean, dir, true, Some(out), extra_ro)
                .env("LEAN_PATH", search)
                .arg("-o")
                .arg(out.join(format!("{file}.olean")))
                .arg(format!("{file}.lean")),
            extra_ro,
        )
    };
    let trusted = dir.join("trusted");
    fs::create_dir(&trusted).map_err(unavailable)?;
    let target_search = backend.search_path(std::iter::once(&trusted).chain(target))?;

    let solution_libs: Vec<_> = target
        .iter()
        .cloned()
        .chain(project_libs.into_iter().filter(|lib| !target.contains(lib)))
        .collect();
    let solution_compile_search = backend.search_path(&solution_libs)?;
    let comparator_mode = backend.mode == "lake_comparator";
    let has_leanexport = backend
        .lean
        .with_file_name(exe_name("leanexport"))
        .is_file();
    let direct_challenge = comparator_mode && (!target.is_empty() || has_leanexport);
    let direct_solution = full_module
        || project.is_some()
        || !target.is_empty()
        || !comparator_mode
        || has_leanexport;

    // Wave 1: compile PlumbTarget, Solution, and Challenge in parallel, while ensuring the
    // cached native VerifyKernel executable exists.
    let (target_res, solution_res, challenge_res, native_vk) = std::thread::scope(|scope| {
        let t_handle = scope.spawn(|| compile("PlumbTarget", &trusted, &target_search, target));
        let s_handle = direct_solution.then(|| {
            scope.spawn(|| compile("Solution", &build, &solution_compile_search, extra_ro))
        });
        let c_handle = direct_challenge
            .then(|| scope.spawn(|| compile("Challenge", &trusted, &target_search, target)));
        let vk_handle = scope.spawn(|| backend.ensure_verify_kernel(cache));
        (
            t_handle.join().expect("PlumbTarget worker panicked"),
            s_handle.map(|h| h.join().expect("Solution worker panicked")),
            c_handle.map(|h| h.join().expect("Challenge worker panicked")),
            vk_handle.join().expect("VerifyKernel build panicked"),
        )
    });
    target_res?;
    if let Some(res) = solution_res {
        res?;
    }
    if let Some(res) = challenge_res {
        res?;
    }

    // Stage the native VerifyKernel binary (or source fallback) before Wave 2 so `trusted` stays
    // read-only during sandboxed verification.
    let staged_vk = if let Some(cached_vk) = native_vk
        && backend.sysroot().is_some()
    {
        let dest = trusted.join(exe_name("verify_kernel"));
        if fs::hard_link(&cached_vk, &dest)
            .or_else(|_| fs::copy(&cached_vk, &dest).map(|_| ()))
            .is_ok()
        {
            Some(dest)
        } else {
            None
        }
    } else {
        None
    };
    if staged_vk.is_none() {
        write("VerifyKernel.lean", include_str!("VerifyKernel.lean"))?;
    }

    if comparator_mode {
        write(
            "lakefile.toml",
            "name = \"plumb\"\n[[lean_lib]]\nname = \"Challenge\"\n[[lean_lib]]\nname = \"Solution\"\n",
        )?;
        write(
            "lake-manifest.json",
            r#"{"version":"1.3.0","packagesDir":".lake/packages","packages":[],"name":"plumb","lakeDir":".lake","fixedToolchain":false}"#,
        )?;
        write("comparator.json",&serde_json::json!({"challenge_module":"Challenge","solution_module":"Solution","theorem_names":["plumb_checked"],"permitted_axioms":POLICY}).to_string())?;
    }

    let run_comparator = || -> Result<PathBuf, LeanFailure> {
        let mut comparator = backend.command(backend.lake.as_ref().unwrap(), dir, false, None);
        comparator.arg("comparator");
        // Lake's comparator also compares these kernel primitives to its independent challenge.
        let targets = "plumb_checked propext Quot.sound Classical.choice Quot Quot.mk Quot.lift Quot.ind Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam";
        let export = |module: &str,
                      search: &std::ffi::OsStr,
                      extra_ro: &[PathBuf]|
         -> Result<PathBuf, LeanFailure> {
            let path = dir.join(format!("{module}.ndjson"));
            let file = fs::File::create(&path).map_err(unavailable)?;
            let mut child = backend
                .command_with_ro_dirs(
                    &backend.lean.with_file_name(exe_name("leanexport")),
                    dir,
                    true,
                    None,
                    extra_ro,
                )
                .env("LEAN_PATH", search)
                .args([module, "--"])
                .args(targets.split_whitespace())
                .stdin(Stdio::null())
                .stdout(file)
                .stderr(Stdio::null())
                .spawn()
                .map_err(unavailable)?;
            if !wait_child(&mut child, timeout_duration())?.success() {
                return Err(rejected("Lean declaration export failed"));
            }
            Ok(path)
        };
        let solution_export_search = if direct_solution {
            Some(backend.search_path(std::iter::once(&build).chain(&solution_libs))?)
        } else {
            None
        };
        let (challenge_export, solution_export) = std::thread::scope(|scope| {
            let c = direct_challenge
                .then(|| scope.spawn(|| export("Challenge", &target_search, target)));
            let s = solution_export_search
                .as_deref()
                .map(|search| scope.spawn(|| export("Solution", search, extra_ro)));
            (
                c.map(|h| h.join().expect("Challenge export panicked")),
                s.map(|h| h.join().expect("Solution export panicked")),
            )
        });
        if let Some(path) = challenge_export {
            comparator.arg("--challenge-from-export").arg(path?);
        }
        if let Some(path) = solution_export {
            comparator.arg("--solution-from-export").arg(path?);
        }
        run(&mut comparator)?;
        Ok(if direct_solution {
            build.clone()
        } else {
            dir.join(".lake/build/lib/lean")
        })
    };

    let run_verify_and_kernel = |libs: PathBuf| -> Result<(String, String), LeanFailure> {
        let libraries: Vec<_> = std::iter::once(libs).chain(solution_libs.clone()).collect();
        let search = backend.search_path(std::iter::once(&trusted).chain(&libraries))?;
        let run_verify = || {
            run_mounted(
                backend
                    .command_with_ro_dirs(&backend.lean, dir, true, None, extra_ro)
                    .env("LEAN_PATH", &search)
                    .arg("Verify.lean"),
                extra_ro,
            )
        };
        let run_kernel = || {
            let mut cmd = if let Some(vk) = &staged_vk {
                let mut c = backend.command_with_ro_dirs(vk, dir, true, None, extra_ro);
                if let Some(sysroot) = backend.sysroot() {
                    c.env("LEAN_SYSROOT", sysroot);
                }
                c
            } else {
                let mut c = backend.command_with_ro_dirs(&backend.lean, dir, true, None, extra_ro);
                c.args(["--run", "VerifyKernel.lean"]);
                c
            };
            cmd.arg(&trusted)
                .args(
                    target
                        .iter()
                        .flat_map(|dir| [std::ffi::OsStr::new("--target"), dir.as_os_str()]),
                )
                .arg("--")
                .args(&libraries);
            run_mounted(&mut cmd, extra_ro)
        };
        let (verify_res, kernel_res) = std::thread::scope(|scope| {
            let v = scope.spawn(run_verify);
            let k = scope.spawn(run_kernel);
            (
                v.join().expect("Verify.lean worker panicked"),
                k.join().expect("VerifyKernel worker panicked"),
            )
        });
        Ok((verify_res?, kernel_res?))
    };

    // Wave 2: when `Solution.olean` is already built in `build`, comparator, Verify.lean, and
    // VerifyKernel are mutually independent and run in parallel.
    let (report, result) = if comparator_mode && direct_solution {
        let (comp_res, vk_res) = std::thread::scope(|scope| {
            let c = scope.spawn(run_comparator);
            let vk = scope.spawn(|| run_verify_and_kernel(build.clone()));
            (
                c.join().expect("comparator worker panicked"),
                vk.join().expect("verify/kernel worker panicked"),
            )
        });
        comp_res?;
        vk_res?
    } else {
        let libs = if comparator_mode {
            run_comparator()?
        } else {
            build.clone()
        };
        run_verify_and_kernel(libs)?
    };

    let reported = inspect_axioms(&report);
    let mut checked: Vec<_> = result
        .trim()
        .split(',')
        .filter(|a| !a.is_empty())
        .map(str::to_owned)
        .collect();
    checked.sort();
    if checked.iter().any(|a| !POLICY.contains(&a.as_str())) {
        return Err(rejected("proof depends on a forbidden axiom"));
    }
    if checked != reported.map_err(rejected)? {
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
    manifest: Option<&serde_json::Value>,
    prebuilt: olean_cache::LocalLibraries,
    dependencies: &[PathBuf],
) -> Result<ProjectBuild<'a>, LeanFailure> {
    // Lake traces tie a workspace build to current sources and package configuration.
    // Check the traces in a private copy so Lake can rebuild only stale proof sources.
    if backend.lake.as_ref().is_some_and(|lake| lake.is_file())
        && let Some(root) = &project.root
        && (prebuilt.own.as_ref().is_some_and(|own| {
            own.join(format!("{}.trace", project.module.replace('.', "/")))
                .is_file()
        }) || (manifest.is_none() && root.join(".lake/packages").is_dir()))
    {
        return Ok(ProjectBuild::Lake(None));
    }
    if !dependencies.is_empty() || prebuilt.own.is_some() {
        let simple = olean_cache::supports_direct_compile(backend, project, memo);
        let source = format!("{}.lean", project.module.replace('.', "/"));
        if (!simple || !project.files.contains_key(&source))
            && let Some(own) = prebuilt.own
            && olean_cache::has_module(std::slice::from_ref(&own), &project.module)
        {
            return Ok(ProjectBuild::Existing(
                std::iter::once(own)
                    .chain(dependencies.iter().cloned())
                    .collect(),
            ));
        }
        if simple || !prebuilt.dependencies.is_empty() {
            return Ok(ProjectBuild::Direct(dependencies.to_vec()));
        }
    }
    let warm = cache.map(|cache| (cache, olean_cache::build_key(backend, project)));
    if let Some(build) = warm
        .as_ref()
        .and_then(|(cache, key)| olean_cache::warm_build(cache, key, &project.module))
    {
        return Ok(ProjectBuild::Cached(build));
    }
    if manifest.is_some_and(|manifest| {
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

impl Project<'_> {
    fn build_hint(&self, detail: &str) -> String {
        format!(
            "{detail}\nRun `lake build` in {} with the installed Lean toolchain, then re-run `plumb check`.",
            self.relative
        )
    }

    fn build_failure(&self, failure: LeanFailure) -> LeanFailure {
        match failure {
            LeanFailure::Blocked(reason, detail) => {
                LeanFailure::Blocked(reason, self.build_hint(&detail))
            }
            LeanFailure::Unresolved(reason, detail) => {
                LeanFailure::Unresolved(reason, self.build_hint(&detail))
            }
        }
    }
}

fn build_project(
    backend: &Backend,
    dir: &Path,
    project: &Project<'_>,
    plan: ProjectBuild<'_>,
    metadata: &mut BTreeMap<String, String>,
) -> Result<Vec<PathBuf>, LeanFailure> {
    let (dependencies, warm) = match plan {
        ProjectBuild::Cached(build) => return Ok(build.libraries),
        ProjectBuild::Existing(libs) => return Ok(libs),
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
        let build = olean_cache::compile_project(backend, &project_dir, project, &deps)
            .map_err(|failure| project.build_failure(failure))?;
        return Ok(std::iter::once(build).chain(deps).collect());
    }
    let lake = backend
        .lake
        .as_ref()
        .filter(|lake| lake.is_file())
        .ok_or_else(|| unavailable("Lake is unavailable"))?;
    if let Some(root) = &project.root {
        snapshot_lake_cache(&root.join(".lake"), &dot_lake).map_err(|error| {
            let detail = diagnostic_excerpt(error.as_bytes(), Some(&project_dir));
            unavailable(format!(
                "Could not copy the Lake cache for {}: {detail}. Check permissions on its .lake directory and free disk space, then re-run `plumb check`.",
                project.relative
            ))
        })?;
    }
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
        )
        .map_err(|failure| project.build_failure(failure))?;
    }
    stage(
        &mut backend.command(lake, &project_dir, true, Some(&project_dir)),
        &["build", &format!("+{}", project.module)],
    )
    .map_err(|failure| project.build_failure(failure))?;
    if !project.files.contains_key("lake-manifest.json") {
        let manifest = project_dir.join("lake-manifest.json");
        if manifest
            .symlink_metadata()
            .is_ok_and(|m| m.is_file() && m.len() <= 1_000_000)
            && let Ok(bytes) = fs::read(manifest)
        {
            record_lake_packages(metadata, &bytes);
        }
    }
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
        && olean_cache::save_build(
            cache,
            &key,
            &libs,
            metadata.get("lake_packages").map(String::as_str),
        )
        .is_some()
        && let Some(saved) = olean_cache::warm_build(cache, &key, &project.module)
    {
        return Ok(saved.libraries);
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
    struct ReadyClaim<'a> {
        name: String,
        pin: Option<String>,
        claim: &'a ResolvedClaim,
        goal: LeanGoal,
        from_std: bool,
        domain_witnessed: bool,
        needs_olean_cache: bool,
    }

    let mut evidence = LeanEvidence::new();
    let mut backends = BTreeMap::new();
    let mut private = None;
    let mut oleans = None;
    let mut ready = Vec::new();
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
        let goal = lower_checked(&prepared.program, claim);
        let guard_failure = match &goal {
            Err(error @ LoweringError::GuardUncertified(_)) => Some(LeanFailure::Unresolved(
                UnresolvedReason::BoundTooLoose,
                error.to_string(),
            )),
            Err(error @ LoweringError::GuardViolated(_)) => Some(rejected(error)),
            _ => None,
        };
        if let Some(failure) = guard_failure {
            evidence.insert(name.clone(), Err(failure));
            continue;
        }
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
        let prepared_claim = backend.as_ref().map_err(unavailable).and_then(|_| {
            let goal = goal.map_err(|err| match err {
                LoweringError::UnsupportedWhere(detail) => {
                    LeanFailure::Blocked(RefusalReason::Unsupported, detail)
                }
                err => rejected(err),
            })?;
            let mut domain_witnessed = true;
            for theory_name in &goal.domain_theories {
                domain_witnessed &= crate::evaluate::compare::consistency::lean_domain_witnessed(
                    &prepared.program,
                    &prepared.program.resolved.theories[theory_name],
                )
                .map_err(|(reason, detail)| LeanFailure::Blocked(reason, detail))?;
            }
            let needs_olean_cache = matches!(claim.method.arg, Some(MethodArg::Lake { .. }))
                || goal.carrier == LeanCarrier::Real;
            if needs_olean_cache {
                oleans.get_or_insert_with(|| {
                    let path = olean_cache::location(cache);
                    olean_cache::status(root, path.as_deref(), true).ok()
                });
            }
            Ok(ReadyClaim {
                name: name.clone(),
                pin,
                claim,
                goal,
                from_std,
                domain_witnessed,
                needs_olean_cache,
            })
        });
        match prepared_claim {
            Ok(job) => ready.push(job),
            Err(err) => {
                evidence.insert(name.clone(), Err(err));
            }
        }
    }
    let cache = private.as_ref().and_then(|c| c.as_deref());
    let olean_dir = oleans.as_ref().and_then(|c| c.as_deref());
    let run_job = |job: &ReadyClaim<'_>| {
        let backend = backends[&job.pin]
            .as_ref()
            .expect("ready claim has available backend");
        let olean_cache = job.needs_olean_cache.then_some(olean_dir).flatten();
        verify_claim(
            backend,
            job.claim,
            &job.goal,
            ClaimInputs {
                root,
                store,
                from_std: job.from_std,
                cache,
                olean_cache,
            },
        )
        .map(|mut proof| {
            proof.domain_witnessed = job.domain_witnessed;
            proof
        })
    };
    if ready.len() <= 1 {
        for job in &ready {
            evidence.insert(job.name.clone(), run_job(job));
        }
    } else {
        use std::sync::{
            Mutex,
            atomic::{AtomicUsize, Ordering},
        };
        let next = AtomicUsize::new(0);
        let results = Mutex::new(BTreeMap::new());
        let workers = ready
            .len()
            .min(std::thread::available_parallelism().map_or(1, usize::from));
        std::thread::scope(|scope| {
            for _ in 0..workers {
                let next = &next;
                let results = &results;
                let ready = &ready;
                let run_job = &run_job;
                scope.spawn(move || {
                    loop {
                        let idx = next.fetch_add(1, Ordering::Relaxed);
                        let Some(job) = ready.get(idx) else {
                            break;
                        };
                        let res = run_job(job);
                        results.lock().unwrap().insert(job.name.clone(), res);
                    }
                });
            }
        });
        evidence.extend(results.into_inner().unwrap());
    }
    check::check_with_memo(prepared, &evidence, audit, memo)
}

struct ClaimInputs<'a> {
    root: &'a Path,
    store: &'a crate::check::MemoryStore,
    from_std: bool,
    cache: Option<&'a Path>,
    olean_cache: Option<&'a Path>,
}

fn verify_claim(
    b: &Backend,
    claim: &ResolvedClaim,
    goal: &LeanGoal,
    inputs: ClaimInputs<'_>,
) -> Result<VerifiedLeanProof, LeanFailure> {
    let ClaimInputs {
        root,
        store,
        from_std,
        cache,
        olean_cache,
    } = inputs;
    let real = goal.carrier == LeanCarrier::Real;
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
                relative: &path.value,
                root: (!from_std).then(|| root.join(&path.value)),
                module,
                theorem: theorem.clone(),
                files,
            };
            (sha, theorem, Some(&project))
        }
        _ => return Err(missing()),
    };
    let manifest = project
        .and_then(|p| p.files.get("lake-manifest.json"))
        .map(|bytes| lake_manifest(bytes, "Lake manifest").map_err(rejected))
        .transpose()?;
    let shared = olean_cache
        .zip(project.zip(manifest.as_ref()))
        .and_then(|(cache, (project, manifest))| {
            olean_cache::dependencies(cache, b, project, manifest)
        })
        .unwrap_or_default();
    // Only an explicitly configured shared cache can supply declarations for a Real target.
    let target_libs: Vec<_> = if real {
        let missing_mathlib = || {
            unavailable(
                "Real-valued Lean claims require a prebuilt Mathlib library in PLUMB_LEAN_OLEAN_CACHE",
            )
        };
        let cache = olean_cache
            .filter(|_| env::var_os("PLUMB_LEAN_OLEAN_CACHE").is_some())
            .ok_or_else(missing_mathlib)?;
        let libs: Vec<_> = olean_cache::standalone_library(cache)
            .into_iter()
            .chain(shared.iter().cloned())
            .collect();
        if !goal
            .imports
            .iter()
            .all(|module| olean_cache::has_module(&libs, module))
        {
            return Err(missing_mathlib());
        }
        libs
    } else {
        Vec::new()
    };
    let local = project
        .and_then(|p| p.root.as_deref())
        .map(|root| olean_cache::workspace_libraries(root, manifest.as_ref()))
        .transpose()
        .map_err(|_| unavailable("unsafe library entry in the Lake project build"))?
        .unwrap_or_default();
    let uses_local_build = project
        .and_then(|p| p.root.as_ref())
        .is_some_and(|root| root.join(".lake/packages").is_dir())
        || local.own.is_some()
        || !local.dependencies.is_empty();
    let mut seen = BTreeSet::new();
    let deps: Vec<_> = target_libs
        .iter()
        .chain(&local.dependencies)
        .chain(&shared)
        .filter(|path| seen.insert(*path))
        .cloned()
        .collect();
    // A Lean metaprogram can execute native I/O during elaboration. Without namespace
    // isolation only pass known closed tactic bodies to the compiler.
    let body = if b.can_sandbox() {
        body.as_str()
    } else {
        leading_lean_code(&body).trim_end()
    };
    if !b.can_sandbox()
        && (project.is_some()
            || real
            || !matches!(
                body,
                "by decide" | "by decide +kernel" | "by rfl" | "rfl" | "by trivial"
            ))
    {
        return Err(unavailable(
            "this proof body requires a sandbox-capable Lean backend",
        ));
    }
    let plan = project
        .map(|project| {
            plan_project(
                b,
                project,
                olean_cache,
                cache,
                manifest.as_ref(),
                local,
                &deps,
            )
        })
        .transpose()?;
    let verifies_built_project = matches!(plan, Some(ProjectBuild::Existing(_)));
    let builds_with_lake = matches!(plan, Some(ProjectBuild::Lake(_)));
    // Lake can rebuild its workspace in place. Always replay mutable local builds,
    // without digesting all of Mathlib just to look up an earlier proof.
    let proof_cache = if uses_local_build || real {
        None
    } else {
        cache
    };
    let libs_digest = |libs: &[PathBuf]| {
        if proof_cache.is_none() {
            return Ok(None);
        }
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
    let mut metadata = BTreeMap::from([
        ("statement_sha256".into(), goal.statement_sha256.clone()),
        ("toolchain".into(), b.version.clone()),
        ("verifier_mode".into(), b.mode.clone()),
    ]);
    if !verifies_built_project {
        metadata.insert("proof_source_sha256".into(), sha.clone());
    }
    if let Some(project) = project {
        if let Some(pin) = project
            .files
            .get("lean-toolchain")
            .map(|bytes| String::from_utf8_lossy(bytes).trim().to_owned())
            .filter(|pin| !pin.is_empty())
        {
            metadata.insert("declared_toolchain".into(), pin);
        }
        if let Some(bytes) = project.files.get("lake-manifest.json") {
            record_lake_packages(&mut metadata, bytes);
        }
    }
    if let Some(ProjectBuild::Cached(build)) = &plan
        && let Some(packages) = &build.lake_packages
    {
        metadata.insert("lake_packages".into(), packages.clone());
    }
    let selected = libs_digest(plan.as_ref().map_or(&[], ProjectBuild::external_libraries))?;
    let axioms = if let Some(a) = cached::<Vec<String>>(proof_cache, &memo_key(&selected))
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
            .map(|(p, plan)| build_project(b, &dir, p, plan, &mut metadata))
            .transpose()?
            .unwrap_or_else(|| deps.clone());
        let mut mounted = BTreeSet::new();
        let extra_ro: Vec<_> = project_libs
            .iter()
            .chain(&target_libs)
            .filter(|p| !p.starts_with(&dir) && mounted.insert(*p))
            .cloned()
            .collect();
        let verified = if selected.is_some() {
            selected
        } else {
            libs_digest(&extra_ro)?
        };
        let axioms = verify(
            b,
            &dir,
            goal,
            body,
            project,
            ProofLibraries {
                project: project_libs,
                target: &target_libs,
                read_only: &extra_ro,
            },
            cache,
        )
        .map_err(|failure| match failure {
            LeanFailure::Blocked(RefusalReason::DomainViolation, detail)
                if !detail.contains('\n') =>
            {
                rejected(format!(
                    "{detail}\nSee the target with `plumb lean goal <file> --claim {}`.",
                    goal.claim
                ))
            }
            failure => failure,
        })?;
        if libs_digest(&extra_ro)? != verified {
            return Err(unavailable(
                "cached Lean libraries changed during verification",
            ));
        }
        if !builds_with_lake || verified.is_some() {
            save(proof_cache, &memo_key(&verified), &axioms);
        }
        axioms
    };
    metadata.insert("axioms".into(), axioms.join(", "));
    let refuted = claim
        .method
        .arg
        .as_ref()
        .is_some_and(MethodArg::is_refutation);
    if refuted {
        metadata.insert("refutation".into(), "true".into());
    }
    Ok(VerifiedLeanProof {
        theorem: project.map_or_else(|| "plumb_checked".into(), |p| p.theorem.clone()),
        refuted,
        domain_witnessed: false,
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
            lower(&prepared.program, c).map_err(|err| RunnerError::Validation(err.to_string()))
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
    if let Ok(goals) = goals(file, Some(claim))
        && let Some(goal) = goals.first()
    {
        let target = goal.proposition.replace('\n', "\n-- ");
        writeln!(starter, "-- Target: {target}")?;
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

#[cfg(test)]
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
        let mut exit_failure = Command::new("/bin/sh");
        exit_failure.args(["-c", "exit 1"]);
        for (mut cmd, expected) in [
            (exit_failure, RefusalReason::DomainViolation),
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

    #[cfg(unix)]
    #[test]
    fn diagnostic_excerpt_strips_canonical_prefix_before_symlink_suffix() {
        let root = tempdir().unwrap();
        let canonical_dir = root.path().join("private/stage");
        fs::create_dir_all(&canonical_dir).unwrap();
        let link_dir = root.path().join("stage");
        std::os::unix::fs::symlink(&canonical_dir, &link_dir).unwrap();
        let canonical = canonical_dir.canonicalize().unwrap();
        let raw = format!(
            "{}/Solution.lean:3:2: error: type mismatch in {}/Verify.lean\n",
            canonical.display(),
            link_dir.display()
        );
        assert_eq!(
            diagnostic_excerpt(raw.as_bytes(), Some(&link_dir)),
            "Solution.lean:3:2: error: type mismatch in Verify.lean"
        );
    }
}
