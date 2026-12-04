use crate::evidence::sha256_hex;
use serde::{Deserialize, Serialize};
use std::{
    env,
    ffi::OsString,
    fs,
    path::{Path, PathBuf},
    process::Command,
};
use tempfile::NamedTempFile;

#[cfg(target_os = "macos")]
const LEAN_SHARED_LIB: &str = "libleanshared.dylib";
#[cfg(windows)]
const LEAN_SHARED_LIB: &str = "libleanshared.dll";
#[cfg(not(any(target_os = "macos", windows)))]
const LEAN_SHARED_LIB: &str = "libleanshared.so";
const SANDBOX_EXEC: &str = "/usr/bin/sandbox-exec";

pub(super) fn exe_name(name: &str) -> String {
    format!("{name}{}", env::consts::EXE_SUFFIX)
}

fn user_home() -> Option<PathBuf> {
    env::var_os(if cfg!(windows) { "USERPROFILE" } else { "HOME" }).map(PathBuf::from)
}

fn elan_home() -> Option<PathBuf> {
    env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| user_home().map(|home| home.join(".elan")))
}

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Backend {
    pub(super) lean: PathBuf,
    pub(super) lake: Option<PathBuf>,
    pub(super) bwrap: Option<PathBuf>,
    pub(super) namespace: Option<PathBuf>,
    pub(super) sandbox_exec: Option<PathBuf>,
    pub(super) version: String,
    pub(super) mode: String,
    pub(super) identity: String,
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
        .or_else(default_cache)
}

#[cfg(unix)]
fn default_cache() -> Option<PathBuf> {
    env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .or_else(|| user_home().map(|home| home.join(".cache")))
        .map(|dir| dir.join("plumb/lean-cache"))
        .or_else(|| {
            let uid = current_uid().ok()?;
            Some(env::temp_dir().join(format!("plumb-lean-cache-{uid}")))
        })
}

#[cfg(not(unix))]
fn default_cache() -> Option<PathBuf> {
    env::var_os("LOCALAPPDATA").map(|dir| PathBuf::from(dir).join("plumb/lean-cache"))
}

#[cfg(unix)]
fn current_uid() -> std::io::Result<u32> {
    use std::os::unix::fs::MetadataExt;
    static UID: std::sync::OnceLock<u32> = std::sync::OnceLock::new();
    if let Some(uid) = UID.get() {
        return Ok(*uid);
    }
    let uid = tempfile::tempfile()?.metadata()?.uid();
    Ok(*UID.get_or_init(|| uid))
}

#[cfg(unix)]
fn in_git_repo(path: &Path, home: Option<&Path>) -> bool {
    for dir in path.ancestors() {
        if home == Some(dir) && dir != path {
            break;
        }
        if dir.join(".git").exists() {
            return true;
        }
    }
    false
}

#[cfg(unix)]
fn check_cache_location(root: &Path, path: &Path, home: Option<&Path>) -> Result<(), String> {
    if path.starts_with(root) || root.starts_with(path) {
        return Err(format!(
            "cache path `{}` overlaps workspace root",
            path.display()
        ));
    }
    if in_git_repo(path, home) {
        return Err(format!(
            "cache path `{}` is inside a git repository",
            path.display()
        ));
    }
    Ok(())
}

#[cfg(unix)]
pub(in crate::runner) fn validate_cache_path(
    root: &Path,
    path: &Path,
    home: Option<&Path>,
    create: bool,
) -> Result<PathBuf, String> {
    use std::{
        os::unix::fs::{DirBuilderExt, MetadataExt},
        path::Component,
    };

    let root = root
        .canonicalize()
        .map_err(|e| format!("cannot canonicalize workspace root: {e}"))?;
    if !path.is_absolute() {
        return Err(format!("cache path `{}` must be absolute", path.display()));
    }
    if path.components().any(|c| c == Component::ParentDir) {
        return Err(format!(
            "cache path `{}` cannot traverse parent directories",
            path.display()
        ));
    }
    let existing = path
        .ancestors()
        .find(|p| p.exists())
        .ok_or_else(|| format!("no existing parent directory for `{}`", path.display()))?;
    let suffix = path
        .strip_prefix(existing)
        .map_err(|e| format!("invalid cache path `{}`: {e}", path.display()))?;
    if suffix
        .components()
        .any(|c| !matches!(c, Component::Normal(_)))
    {
        return Err(format!(
            "cache path `{}` cannot traverse parent directories",
            path.display()
        ));
    }
    let home = home.and_then(|h| h.canonicalize().ok());
    let resolved = existing
        .canonicalize()
        .map_err(|e| format!("cannot canonicalize cache ancestor: {e}"))?
        .join(suffix);
    check_cache_location(&root, &resolved, home.as_deref())?;
    if create {
        let mut builder = fs::DirBuilder::new();
        builder
            .mode(0o700)
            .recursive(true)
            .create(&resolved)
            .map_err(|e| {
                format!(
                    "cannot create cache directory `{}`: {e}",
                    resolved.display()
                )
            })?;
    }
    if !resolved.exists() {
        if resolved.symlink_metadata().is_ok() {
            return Err(format!(
                "cache path `{}` is a broken symlink",
                resolved.display()
            ));
        }
        return Ok(resolved);
    }
    let real = resolved
        .canonicalize()
        .map_err(|e| format!("cannot canonicalize cache directory: {e}"))?;
    let metadata = real
        .metadata()
        .map_err(|e| format!("cannot inspect cache directory: {e}"))?;
    if !metadata.is_dir() {
        return Err(format!(
            "cache path `{}` is not a directory",
            real.display()
        ));
    }
    check_cache_location(&root, &real, home.as_deref())?;
    let uid = current_uid().map_err(|e| format!("cannot determine current user id: {e}"))?;
    if metadata.uid() != uid {
        return Err(format!(
            "cache directory `{}` is not owned by the current user",
            real.display()
        ));
    }
    let mode = metadata.mode() & 0o777;
    if mode & 0o077 != 0 {
        return Err(format!(
            "cache directory `{}` has permissions {:04o}; require 0700 (run chmod 700 or choose an unused path)",
            real.display(),
            mode
        ));
    }
    Ok(real)
}

#[cfg(unix)]
pub(super) fn private_cache_status(root: &Path, create: bool) -> Result<PathBuf, String> {
    let path = cache_location().ok_or_else(|| "no cache directory configured".to_string())?;
    validate_cache_path(root, &path, user_home().as_deref(), create)
}

#[cfg(not(unix))]
pub(super) fn private_cache_status(_root: &Path, _create: bool) -> Result<PathBuf, String> {
    Err("private Lean cache requires a Unix filesystem".into())
}

pub(super) fn private_cache(root: &Path) -> Option<PathBuf> {
    private_cache_status(root, true).ok()
}

pub(super) fn cached<T: serde::de::DeserializeOwned>(cache: Option<&Path>, key: &str) -> Option<T> {
    let path = cache?.join(key);
    if !path.symlink_metadata().ok()?.is_file() {
        return None;
    }
    let bytes = fs::read(path).ok()?;
    crate::domain::json::parse_json_strict(&bytes, "private Lean cache").ok()
}
pub(super) fn save<T: Serialize>(cache: Option<&Path>, key: &str, value: &T) -> Option<()> {
    let cache = cache?;
    let mut file = NamedTempFile::new_in(cache).ok()?;
    serde_json::to_writer(file.as_file_mut(), value).ok()?;
    file.persist(cache.join(key)).ok()?;
    Some(())
}

pub(super) fn snapshot_lake_cache(source: &Path, destination: &Path) -> Result<(), String> {
    let is_directory = |path: &Path| match path.symlink_metadata() {
        Ok(metadata) => Ok(metadata.is_dir()),
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => Ok(false),
        Err(error) => Err(error),
    };
    if !is_directory(source).map_err(|error| format!("could not inspect .lake: {error}"))? {
        return Ok(());
    }
    // Let Lake update its private copy. Reflinks keep large prebuilt libraries cheap to stage
    // on supported filesystems, and no file is shared writable with the user's project.
    for name in ["packages", "build"] {
        let source = source.join(name);
        if !is_directory(&source)
            .map_err(|error| format!("could not inspect .lake/{name}: {error}"))?
        {
            continue;
        }
        let dest = destination.join(name);
        let mut cp = Command::new("/bin/cp");
        cp.args(["-R", "-P"]);
        if cfg!(target_os = "linux") {
            cp.args(["--reflink=auto", "--preserve=timestamps"]);
        } else {
            cp.arg("-p");
        }
        let output = cp
            .arg(source)
            .arg(&dest)
            .output()
            .map_err(|error| format!("could not start cp for .lake/{name}: {error}"))?;
        if !output.status.success() {
            let detail = String::from_utf8_lossy(&output.stderr);
            return Err(format!(
                "cp failed for .lake/{name} ({}): {}",
                output.status,
                detail.trim()
            ));
        }
    }
    Ok(())
}

#[cfg(not(unix))]
fn fingerprint(path: &Path) -> Option<String> {
    let real = path.canonicalize().ok()?;
    let m = real.metadata().ok()?;
    Some(format!(
        "{}:{}:{:?}",
        real.display(),
        m.len(),
        m.modified().ok()?
    ))
}
#[cfg(unix)]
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

fn lean_candidates(root: &Path, project_pin: Option<&str>) -> Vec<PathBuf> {
    if let Some(path) = env::var_os("PLUMB_LEAN_BIN") {
        return vec![path.into()];
    }
    let elan = elan_home();
    let lean_exe = exe_name("lean");
    let workspace_pin = fs::read_to_string(root.join("lean-toolchain")).ok();
    let [project, workspace] = [project_pin, workspace_pin.as_deref()].map(|pin| {
        pin.map(|pin| {
            let pin = pin.trim();
            let release = pin.strip_prefix('v').unwrap_or(pin);
            if release.starts_with("4.") {
                format!("leanprover--lean4---v{release}")
            } else {
                pin.replace('/', "--").replace(':', "---")
            }
        })
    });
    let mut installed = Vec::new();
    let preference = |name: &str| {
        if project.as_deref() == Some(name) {
            2
        } else if workspace.as_deref() == Some(name) {
            1
        } else {
            0
        }
    };
    if let Some(elan) = &elan
        && let Ok(entries) = fs::read_dir(elan.join("toolchains"))
    {
        for entry in entries.flatten() {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            let release = name.rsplit_once("---v").map_or("", |(_, version)| version);
            let (version, prerelease) = release.split_once('-').unwrap_or((release, ""));
            let version: Vec<_> = version
                .split('.')
                .map_while(|n| n.parse::<u32>().ok())
                .collect();
            installed.push((
                preference(&name),
                true,
                version,
                prerelease.is_empty(),
                entry.path().join("bin").join(&lean_exe),
            ));
        }
    }
    if let Some(path) = executable(&lean_exe) {
        let header = path.canonicalize().ok().and_then(|bin| {
            fs::read_to_string(bin.parent()?.parent()?.join("include/lean/version.h")).ok()
        });
        let version = header
            .as_deref()
            .and_then(|h| {
                h.lines()
                    .find_map(|line| line.strip_prefix("#define LEAN_VERSION_STRING "))
            })
            .map(|v| v.trim_matches('"'));
        let priority = version.map_or(0, |v| preference(&format!("leanprover--lean4---v{v}")));
        installed.push((priority, false, Vec::new(), false, path));
    }
    installed.sort_by(|a, b| b.cmp(a));
    installed.dedup();
    let mut paths: Vec<_> = installed.into_iter().map(|(_, _, _, _, p)| p).collect();
    if let Some(path) = elan
        .map(|p| p.join("bin").join(&lean_exe))
        .filter(|p| !paths.contains(p))
    {
        paths.push(path);
    }
    paths
}

pub(super) fn discover(
    root: &Path,
    cache: Option<&Path>,
    project_pin: Option<&str>,
) -> Result<Backend, String> {
    discover_inner(root, cache, true, project_pin)
}

fn discover_inner(
    root: &Path,
    cache: Option<&Path>,
    write_cache: bool,
    project_pin: Option<&str>,
) -> Result<Backend, String> {
    if env::var("PLUMB_LEAN_DISABLE").as_deref() == Ok("1") {
        return Err("Lean disabled by PLUMB_LEAN_DISABLE".into());
    }
    let lean_exe = exe_name("lean");
    let lake_exe = exe_name("lake");
    let elan_exe = exe_name("elan");
    let elan_bin = elan_home().map(|p| p.join("bin"));
    let canonical_elan_bin = elan_bin.as_ref().and_then(|p| p.canonicalize().ok());
    for candidate in lean_candidates(root, project_pin) {
        let Ok(lean) = candidate.canonicalize() else {
            continue;
        };
        // Elan proxies are hardlinks or symlinks and cannot identify a selected compiler for caching.
        let proxy = lean
            .file_name()
            .is_some_and(|s| s.eq_ignore_ascii_case(&elan_exe))
            || candidate
                .parent()
                .is_some_and(|p| elan_bin.as_deref() == Some(p) || p.ends_with(".elan/bin"))
            || canonical_elan_bin
                .as_deref()
                .is_some_and(|bin| lean.parent() == Some(bin));
        let lake = env::var_os("PLUMB_LAKE_BIN")
            .map(PathBuf::from)
            .or_else(|| Some(candidate.with_file_name(&lake_exe)).filter(|p| p.is_file()))
            .or_else(|| executable(&lake_exe));
        let bwrap = cfg!(target_os = "linux")
            .then(|| executable("bwrap"))
            .flatten();
        let namespace = executable("unshare")
            .filter(|_| cfg!(target_os = "linux") && Path::new("/usr/bin/setpriv").is_file());
        let sandbox_exec = cfg!(target_os = "macos")
            .then(|| PathBuf::from(SANDBOX_EXEC))
            .filter(|p| p.is_file());
        let key = sha256_hex(
            format!(
                "backend:{:?}",
                (
                    &candidate,
                    sha256_hex(include_bytes!("../VerifyKernel.lean")),
                    fingerprint(&lean),
                    lake.as_deref().and_then(fingerprint),
                    bwrap.as_deref().and_then(fingerprint),
                    namespace.as_deref().and_then(fingerprint),
                    sandbox_exec.as_deref().and_then(fingerprint),
                    lean.parent().and_then(shared_library_fingerprint)
                )
            )
            .as_bytes(),
        );
        if !proxy && let Some(found) = cached(cache, &key) {
            return Ok(found);
        }
        let proxy_stage = (proxy && env::var_os("PLUMB_LEAN_BIN").is_none())
            .then(tempfile::tempdir)
            .transpose()
            .map_err(|error| error.to_string())?;
        let discovery_dir = proxy_stage.as_ref().map_or(root, |stage| stage.path());
        let Ok(out) = Command::new(&candidate)
            .current_dir(discovery_dir)
            .arg("--version")
            .output()
        else {
            continue;
        };
        let version = String::from_utf8_lossy(&out.stdout).trim().to_owned();
        if !out.status.success() || !version.starts_with("Lean (version 4.") {
            continue;
        }
        let Ok(prefix) = Command::new(&candidate)
            .current_dir(discovery_dir)
            .arg("--print-prefix")
            .output()
        else {
            continue;
        };
        if !prefix.status.success() {
            continue;
        }
        let Ok(lean) = Path::new(String::from_utf8_lossy(&prefix.stdout).trim())
            .join("bin")
            .join(&lean_exe)
            .canonicalize()
        else {
            continue;
        };
        let lake = if env::var_os("PLUMB_LAKE_BIN").is_some() {
            lake
        } else {
            Some(lean.with_file_name(&lake_exe))
                .filter(|p| p.is_file())
                .or(lake)
        };
        let sandbox = bwrap.filter(|b| {
            Command::new(b)
                .args(["--ro-bind", "/", "/", "--unshare-all", "--", "/bin/true"])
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
        let namespace = namespace.filter(|p| {
            sandbox.is_none()
                && Command::new(p)
                    .args(["--map-root-user", "--net", "--mount", "--", "/bin/true"])
                    .output()
                    .is_ok_and(|o| o.status.success())
        });
        let probe_seatbelt = sandbox_exec.is_some();
        let mut backend = Backend {
            namespace,
            sandbox_exec,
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
        let probe = tempfile::tempdir().map_err(|e| e.to_string())?;
        let source = concat!(
            include_str!("../VerifyKernel.lean"),
            "\nexample : (1 : Rat) = 1 := by decide +kernel\n"
        );
        fs::write(probe.path().join("Probe.lean"), source).map_err(|e| e.to_string())?;
        let sandboxed = if backend.sandbox_exec.is_some() {
            let output = probe.path().join("build");
            fs::create_dir(&output).map_err(|e| e.to_string())?;
            super::run(
                backend
                    .command(&backend.lean, probe.path(), true, Some(&output))
                    .args(["-o", "build/Probe.olean", "Probe.lean"]),
            )
            .is_ok()
        } else {
            false
        };
        if !sandboxed {
            backend.sandbox_exec = None;
            if !backend
                .command(&backend.lean, probe.path(), false, None)
                .arg("Probe.lean")
                .output()
                .is_ok_and(|o| o.status.success())
            {
                continue;
            }
        }
        if write_cache && !proxy && (!probe_seatbelt || sandboxed) {
            save(cache, &key, &backend);
        }
        return Ok(backend);
    }
    Err("Install a Lean 4 toolchain with elan or set PLUMB_LEAN_BIN".into())
}

fn shared_library_fingerprint(bin: &Path) -> Option<String> {
    if cfg!(windows) {
        fingerprint(&bin.join(LEAN_SHARED_LIB))
    } else {
        fingerprint(&bin.parent()?.join("lib/lean").join(LEAN_SHARED_LIB))
    }
}

pub fn doctor(root: &Path) -> serde_json::Value {
    let cache_status = private_cache_status(root, false);
    let backend = discover_inner(
        root,
        cache_status.as_ref().ok().map(PathBuf::as_path),
        false,
        None,
    );
    let olean_cache =
        super::olean_cache::location(cache_status.as_ref().ok().map(PathBuf::as_path));
    let olean_status = super::olean_cache::status(root, olean_cache.as_deref(), false);
    let toolchain = backend
        .as_ref()
        .ok()
        .and_then(super::olean_cache::toolchain_version);
    let elan = exe_name("elan");
    serde_json::json!({
        "available": backend.is_ok(),
        "backend": backend.as_ref().ok(),
        "detail": backend.as_ref().err(),
        "elan": executable(&elan).or_else(|| elan_home().map(|p| p.join("bin").join(elan)).filter(|p| p.is_file())),
        "cache": cache_location(),
        "cache_active": cache_status.is_ok(),
        "cache_detail": cache_status.as_ref().err(),
        "olean_cache": olean_cache,
        "olean_cache_active": olean_status.is_ok(),
        "olean_cache_detail": olean_status.as_ref().err(),
        "olean_cache_toolchain": toolchain,
        "olean_cache_layout": {
            "packages": "packages/<name>/<rev>/<lean-version>/lib/lean",
            "manifests": "manifests/<manifest-sha256>/<lean-version>/lib/lean",
            "builds": "builds/<key>/",
        },
    })
}

fn macos_sandbox_args(
    tools: &Path,
    stage: &Path,
    writable: Option<&Path>,
    exe: &Path,
    extra_ro: &[PathBuf],
) -> Vec<OsString> {
    const PROFILE: &str = r#"
(version 1)
(deny default)
(deny network*)
(allow process-fork)
(allow process-exec (subpath (param "TOOLS")))
(allow file-read*
    (subpath "/System")
    (subpath "/usr")
    (subpath "/bin")
    (subpath "/Library/Apple")
    (subpath "/dev")
    (subpath "/private/var/db/dyld")
    (subpath (param "TOOLS"))
    (subpath (param "STAGE")))
(allow file-write* (subpath (param "OUTPUT")) (literal "/dev/null"))
"#;
    let param = |name: &str, path: &Path| {
        let mut value = OsString::from(name);
        value.push(path);
        value
    };
    let mut args = vec![
        "-D".into(),
        param("STAGE=", stage),
        "-D".into(),
        param("TOOLS=", tools),
        "-D".into(),
        param("OUTPUT=", writable.unwrap_or(Path::new("/dev/null"))),
    ];
    let mut profile = PROFILE.to_owned();
    for (i, path) in extra_ro.iter().enumerate() {
        let name = format!("OLEAN{i}");
        args.extend(["-D".into(), param(&format!("{name}="), path)]);
        profile.push_str(&format!(r#"(allow file-read* (subpath (param "{name}")))"#));
    }
    args.extend(["-p".into(), profile.into(), exe.into()]);
    args
}

fn macos_sandbox_command(
    sandbox_exec: &Path,
    tools: &Path,
    stage: &Path,
    writable: Option<&Path>,
    exe: &Path,
    extra_ro: &[PathBuf],
) -> Command {
    let canonical = |path: &Path| path.canonicalize().unwrap_or_else(|_| path.to_owned());
    let tools = canonical(tools);
    let stage = canonical(stage);
    let output = writable.map(canonical);
    let mut cmd = Command::new(sandbox_exec);
    let extra_ro: Vec<_> = extra_ro.iter().map(|path| canonical(path)).collect();
    cmd.args(macos_sandbox_args(
        &tools,
        &stage,
        output.as_deref(),
        exe,
        &extra_ro,
    ));
    cmd
}

impl Backend {
    /// Compile and cache `VerifyKernel.lean` as a native executable keyed by `self.identity`.
    /// Returns `None` if caching is unavailable, macOS Seatbelt restricts exec to `TOOLS`,
    /// or `leanc` fails, allowing callers to fall back cleanly to `lean --run VerifyKernel.lean`.
    #[cfg(unix)]
    pub(super) fn ensure_verify_kernel(&self, cache: Option<&Path>) -> Option<PathBuf> {
        use std::os::unix::fs::PermissionsExt;
        if self.sandbox_exec.is_some() {
            return None;
        }
        let cache = cache?;
        let leanc = self.lean.with_file_name(exe_name("leanc"));
        if !leanc.is_file() {
            return None;
        }
        let dest = cache.join(format!("verify-kernel-{}", self.identity));
        if dest.symlink_metadata().is_ok_and(|m| m.is_file()) {
            return Some(dest);
        }
        static BUILD_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());
        let _guard = BUILD_LOCK.lock().unwrap_or_else(|e| e.into_inner());
        if dest.symlink_metadata().is_ok_and(|m| m.is_file()) {
            return Some(dest);
        }
        let stage = tempfile::tempdir().ok()?;
        fs::write(
            stage.path().join("VerifyKernel.lean"),
            include_str!("../VerifyKernel.lean"),
        )
        .ok()?;
        let bin = self.lean.parent()?;
        let path_env = env::join_paths([bin, Path::new("/usr/bin"), Path::new("/bin")]).ok()?;
        let c_out = Command::new(&self.lean)
            .current_dir(stage.path())
            .env_clear()
            .env("PATH", &path_env)
            .env("HOME", stage.path())
            .env("LANG", "C.UTF-8")
            .args(["-c", "VerifyKernel.c", "VerifyKernel.lean"])
            .output()
            .ok()?;
        if !c_out.status.success() {
            return None;
        }
        let built = stage.path().join("verify_kernel");
        let link_out = Command::new(&leanc)
            .current_dir(stage.path())
            .env_clear()
            .env("PATH", &path_env)
            .env("HOME", stage.path())
            .env("LANG", "C.UTF-8")
            .args(["-O0", "-o", "verify_kernel", "VerifyKernel.c"])
            .output()
            .ok()?;
        if !link_out.status.success() || !built.is_file() {
            return None;
        }
        let mut tmp = NamedTempFile::new_in(cache).ok()?;
        let mut src = fs::File::open(&built).ok()?;
        std::io::copy(&mut src, tmp.as_file_mut()).ok()?;
        fs::set_permissions(tmp.path(), fs::Permissions::from_mode(0o700)).ok()?;
        match tmp.persist(&dest) {
            Ok(_) => Some(dest),
            Err(_) if dest.symlink_metadata().is_ok_and(|m| m.is_file()) => Some(dest),
            Err(_) => None,
        }
    }

    #[cfg(not(unix))]
    pub(super) fn ensure_verify_kernel(&self, _cache: Option<&Path>) -> Option<PathBuf> {
        None
    }

    pub(super) fn sysroot(&self) -> Option<&Path> {
        self.lean.parent()?.parent()
    }

    pub(super) fn search_path<'a>(
        &self,
        dirs: impl IntoIterator<Item = &'a PathBuf>,
    ) -> Result<OsString, super::LeanFailure> {
        let builtin = self.lean.parent().unwrap().join("../lib/lean");
        env::join_paths(std::iter::once(builtin).chain(dirs.into_iter().cloned()))
            .map_err(super::unavailable)
    }

    pub(super) fn can_sandbox(&self) -> bool {
        self.bwrap.is_some() || self.namespace.is_some() || self.sandbox_exec.is_some()
    }

    pub(super) fn command(
        &self,
        exe: &Path,
        dir: &Path,
        sandbox: bool,
        writable: Option<&Path>,
    ) -> Command {
        self.command_with_ro_dirs(exe, dir, sandbox, writable, &[])
    }

    pub(super) fn command_with_ro_dirs(
        &self,
        exe: &Path,
        dir: &Path,
        sandbox: bool,
        writable: Option<&Path>,
        extra_ro: &[PathBuf],
    ) -> Command {
        let bin = self.lean.parent().unwrap();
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
            for path in extra_ro {
                c.arg("--ro-bind").arg(path).arg(path);
            }
            c.arg("--chdir").arg(dir).arg("--").arg(exe);
            c
        } else if sandbox && let Some(namespace) = &self.namespace {
            let mut c = Command::new(namespace);
            c.args([
                "--map-root-user",
                "--mount",
                "--pid",
                "--ipc",
                "--net",
                "--fork",
                "--kill-child",
                "--",
                "/bin/sh",
                "-c",
                include_str!("../lean_namespace.sh"),
                "plumb",
            ])
            .arg(bin.parent().unwrap())
            .arg(dir)
            .arg(writable.unwrap_or(Path::new("")))
            .arg(extra_ro.len().to_string())
            .args(extra_ro)
            .arg(exe);
            c
        } else if sandbox && let Some(sandbox_exec) = &self.sandbox_exec {
            macos_sandbox_command(
                sandbox_exec,
                bin.parent().unwrap(),
                dir,
                writable,
                exe,
                extra_ro,
            )
        } else {
            Command::new(exe)
        };
        cmd.current_dir(dir).env_clear();
        #[cfg(windows)]
        {
            const RUNTIME_ENV: [&str; 6] =
                ["SystemRoot", "COMSPEC", "TEMP", "TMP", "PATHEXT", "WINDIR"];
            cmd.envs(
                RUNTIME_ENV
                    .into_iter()
                    .filter_map(|key| env::var_os(key).map(|value| (key, value))),
            );
            let system = env::var_os("SystemRoot")
                .or_else(|| env::var_os("WINDIR"))
                .map(PathBuf::from)
                .filter(|path| path.is_absolute())
                .map(|root| root.join("System32"))
                .filter(|path| path.is_dir());
            cmd.env(
                "PATH",
                env::join_paths(std::iter::once(bin.to_owned()).chain(system)).unwrap(),
            );
        }
        #[cfg(not(windows))]
        {
            cmd.env(
                "PATH",
                env::join_paths([bin, Path::new("/usr/bin"), Path::new("/bin")]).unwrap(),
            )
            .env(
                "HOME",
                if cfg!(target_os = "macos") {
                    dir
                } else {
                    Path::new("/tmp")
                },
            )
            .env("LANG", "C.UTF-8");
        }
        cmd
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[cfg(unix)]
    #[test]
    fn lake_cache_copy_reports_a_failed_cp() {
        let tmp = tempfile::tempdir().unwrap();
        let source = tmp.path().join("source");
        let destination = tmp.path().join("destination");
        fs::create_dir_all(source.join("build")).unwrap();
        fs::create_dir(&destination).unwrap();
        fs::write(destination.join("build"), "file in place of directory").unwrap();
        let error = snapshot_lake_cache(&source, &destination).unwrap_err();
        assert!(error.contains("cp failed for .lake/build"), "{error}");
    }

    #[test]
    fn native_executable_names_use_the_platform_suffix() {
        for name in ["lean", "lake", "elan", "leanexport"] {
            assert_eq!(
                exe_name(name),
                if cfg!(windows) {
                    format!("{name}.exe")
                } else {
                    name.into()
                }
            );
        }
    }

    #[test]
    fn macos_sandbox_scopes_writes_and_denies_network() {
        let tools = Path::new("/private/var/Lean Toolchain");
        let stage = Path::new("/private/tmp/stage");
        let output = Path::new("/private/tmp/stage/build");
        let exe = Path::new("/private/var/Lean Toolchain/bin/lean");
        let args = macos_sandbox_args(tools, stage, Some(output), exe, &[]);
        assert_eq!(
            &args[..7],
            [
                "-D",
                "STAGE=/private/tmp/stage",
                "-D",
                "TOOLS=/private/var/Lean Toolchain",
                "-D",
                "OUTPUT=/private/tmp/stage/build",
                "-p",
            ]
        );
        let profile = args[7].to_str().unwrap();
        assert!(profile.contains("(deny default)"));
        assert!(profile.contains("(deny network*)"));
        for forbidden in ["(allow process*)", "(allow mach-lookup)", "/private/tmp"] {
            assert!(!profile.contains(forbidden));
        }
        assert!(profile.contains("(allow process-fork)"));
        assert!(profile.contains(r#"(allow process-exec (subpath (param "TOOLS")))"#));
        assert!(profile.contains(r#"(subpath "/private/var/db/dyld")"#));
        assert_eq!(
            profile
                .lines()
                .filter(|line| line.contains("file-write"))
                .collect::<Vec<_>>(),
            [r#"(allow file-write* (subpath (param "OUTPUT")) (literal "/dev/null"))"#]
        );
        assert_eq!(args[8], exe.as_os_str());
        let read_only = macos_sandbox_args(tools, stage, None, exe, &[]);
        assert_eq!(read_only[5], "OUTPUT=/dev/null");
        let library = PathBuf::from("/private/var/prebuilt/mathlib");
        let args = macos_sandbox_args(tools, stage, None, exe, &[library]);
        assert_eq!(args[6], "-D");
        assert_eq!(args[7], "OLEAN0=/private/var/prebuilt/mathlib");
        let profile = args[9].to_str().unwrap();
        assert!(profile.contains(r#"(allow file-read* (subpath (param "OLEAN0")))"#));
        assert_eq!(profile.matches("file-write").count(), 1);
    }

    #[cfg(unix)]
    #[test]
    fn macos_sandbox_resolves_symlinked_profile_paths() {
        use std::os::unix::fs::symlink;
        let tmp = tempfile::tempdir().unwrap();
        let real = tmp.path().canonicalize().unwrap().join("real");
        let alias = tmp.path().join("alias");
        fs::create_dir_all(real.join("stage/build")).unwrap();
        fs::create_dir(real.join("tools")).unwrap();
        symlink(&real, &alias).unwrap();
        let exe = real.join("tools/bin/lean");
        let cmd = macos_sandbox_command(
            Path::new(SANDBOX_EXEC),
            &alias.join("tools"),
            &alias.join("stage"),
            Some(&alias.join("stage/build")),
            &exe,
            &[],
        );
        assert_eq!(
            cmd.get_args().collect::<Vec<_>>(),
            macos_sandbox_args(
                &real.join("tools"),
                &real.join("stage"),
                Some(&real.join("stage/build")),
                &exe,
                &[],
            )
        );
    }

    #[cfg(windows)]
    #[test]
    fn windows_command_keeps_windows_runtime_environment() {
        let stage = tempfile::tempdir().unwrap();
        let bin = stage.path().join("bin");
        let backend = Backend {
            lean: bin.join("lean.exe"),
            lake: None,
            bwrap: None,
            namespace: None,
            sandbox_exec: None,
            version: String::new(),
            mode: "lean_kernel_check".into(),
            identity: String::new(),
        };
        let cmd = backend.command(&backend.lean, stage.path(), true, None);
        assert_eq!(cmd.get_program(), backend.lean.as_os_str());
        let mut vars = cmd.get_envs().collect::<std::collections::BTreeMap<_, _>>();
        let path = vars.remove(std::ffi::OsStr::new("PATH")).unwrap().unwrap();
        assert_eq!(env::split_paths(path).next(), Some(bin));
        for key in ["SystemRoot", "COMSPEC", "TEMP", "TMP", "PATHEXT", "WINDIR"] {
            assert_eq!(
                vars.remove(std::ffi::OsStr::new(key)).flatten(),
                env::var_os(key).as_deref()
            );
        }
        assert!(vars.is_empty(), "{vars:?}");
    }

    #[cfg(not(unix))]
    #[test]
    fn private_cache_is_refused_without_unix_permissions() {
        let root = tempfile::tempdir().unwrap();
        for create in [false, true] {
            assert_eq!(
                private_cache_status(root.path(), create).unwrap_err(),
                "private Lean cache requires a Unix filesystem"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn cache_paths_refuse_relative_traversal_overlap_and_git_repositories() {
        let tmp = tempfile::tempdir().unwrap();
        let home = env::var_os("HOME").map(PathBuf::from);
        let workspace = tmp.path().join("workspace");
        let repo = tmp.path().join("repo");
        fs::create_dir(&workspace).unwrap();
        fs::create_dir(&repo).unwrap();
        fs::write(repo.join(".git"), "gitdir: elsewhere").unwrap();
        let cache = tmp.path().join("cache");
        for (path, error) in [
            (PathBuf::from("cache"), "must be absolute"),
            (
                workspace.join("../cache"),
                "cannot traverse parent directories",
            ),
            (workspace.join("cache"), "overlaps workspace root"),
            (tmp.path().to_owned(), "overlaps workspace root"),
            (repo.join("cache"), "inside a git repository"),
        ] {
            let e = validate_cache_path(&workspace, &path, home.as_deref(), true).unwrap_err();
            assert!(e.contains(error), "{e}");
        }
        validate_cache_path(&workspace, &cache, home.as_deref(), false).unwrap();
        assert!(!cache.exists());
        let created = validate_cache_path(&workspace, &cache, home.as_deref(), true).unwrap();
        assert_eq!(created, cache.canonicalize().unwrap());
    }

    #[cfg(unix)]
    #[test]
    fn cache_allows_home_dotfiles_git_but_rejects_project_repos_and_open_modes() {
        use std::os::unix::fs::PermissionsExt;
        let tmp = tempfile::tempdir().unwrap();
        let fake_home = tmp.path().join("home");
        let workspace = fake_home.join("Projects/demo");
        let default_cache = fake_home.join(".cache/plumb/lean-cache");
        fs::create_dir_all(fake_home.join(".git")).unwrap();
        fs::create_dir_all(&workspace).unwrap();

        // A dotfiles `.git` in $HOME must not disable ~/.cache/plumb/lean-cache.
        let created =
            validate_cache_path(&workspace, &default_cache, Some(&fake_home), true).unwrap();
        assert_eq!(created, default_cache.canonicalize().unwrap());

        // Using $HOME itself (which owns `.git`) or overlapping the workspace is still refused.
        let home_err =
            validate_cache_path(&workspace, &fake_home, Some(&fake_home), false).unwrap_err();
        assert!(
            home_err.contains("overlaps workspace root") || home_err.contains("git repository"),
            "{home_err}"
        );
        let ws_err = validate_cache_path(
            &workspace,
            &workspace.join("cache"),
            Some(&fake_home),
            false,
        )
        .unwrap_err();
        assert!(ws_err.contains("overlaps workspace root"), "{ws_err}");

        // A nested git repo under $HOME must still be refused.
        let repo = fake_home.join("other-repo");
        fs::create_dir_all(repo.join(".git")).unwrap();
        let repo_err =
            validate_cache_path(&workspace, &repo.join("cache"), Some(&fake_home), false)
                .unwrap_err();
        assert!(repo_err.contains("git repository"), "{repo_err}");

        // A pre-created 0755 directory must be refused with an explicit permissions reason.
        let open_cache = fake_home.join("open-cache");
        fs::create_dir_all(&open_cache).unwrap();
        fs::set_permissions(&open_cache, fs::Permissions::from_mode(0o755)).unwrap();
        let mode_err =
            validate_cache_path(&workspace, &open_cache, Some(&fake_home), false).unwrap_err();
        assert!(
            mode_err.contains("0755") && mode_err.contains("0700"),
            "{mode_err}"
        );
    }
}
