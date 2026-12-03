use crate::evidence::sha256_hex;
use serde::{Deserialize, Serialize};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
};
use tempfile::NamedTempFile;

#[derive(Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Backend {
    pub(super) lean: PathBuf,
    pub(super) lake: Option<PathBuf>,
    pub(super) bwrap: Option<PathBuf>,
    pub(super) namespace: Option<PathBuf>,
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
        .or_else(|| {
            env::var_os("XDG_CACHE_HOME")
                .map(PathBuf::from)
                .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".cache")))
                .map(|dir| dir.join("plumb/lean-cache"))
                .or_else(temp_cache)
        })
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
fn temp_cache() -> Option<PathBuf> {
    let uid = current_uid().ok()?;
    Some(env::temp_dir().join(format!("plumb-lean-cache-{uid}")))
}

#[cfg(not(unix))]
fn temp_cache() -> Option<PathBuf> {
    env::var_os("LOCALAPPDATA").map(|d| PathBuf::from(d).join("plumb/lean-cache"))
}

#[cfg(not(unix))]
pub(super) fn private_cache_status(_root: &Path, _create: bool) -> Result<PathBuf, String> {
    Err("private Lean cache requires a Unix filesystem".into())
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
pub(in crate::runner) fn validate_cache_path(
    root: &Path,
    path: &Path,
    home: Option<&Path>,
    create: bool,
) -> Result<PathBuf, String> {
    use std::os::unix::fs::{DirBuilderExt, MetadataExt};
    let root = root
        .canonicalize()
        .map_err(|e| format!("cannot canonicalize workspace root: {e}"))?;
    if !path.is_absolute() {
        return Err(format!("cache path `{}` must be absolute", path.display()));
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
        .any(|c| !matches!(c, std::path::Component::Normal(_)))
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
    if resolved.starts_with(&root) || root.starts_with(&resolved) {
        return Err(format!(
            "cache path `{}` overlaps workspace root",
            resolved.display()
        ));
    }
    if in_git_repo(&resolved, home.as_deref()) {
        return Err(format!(
            "cache path `{}` is inside a git repository",
            resolved.display()
        ));
    }
    if create {
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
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
    let uid = current_uid().map_err(|e| format!("cannot determine current user id: {e}"))?;
    if metadata.uid() != uid {
        return Err(format!(
            "cache directory `{}` is not owned by the current user",
            real.display()
        ));
    }
    if real.starts_with(&root) || root.starts_with(&real) {
        return Err(format!(
            "cache path `{}` overlaps workspace root",
            real.display()
        ));
    }
    if in_git_repo(&real, home.as_deref()) {
        return Err(format!(
            "cache path `{}` is inside a git repository",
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
    let home = env::var_os("HOME").map(PathBuf::from);
    validate_cache_path(root, &path, home.as_deref(), create)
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

fn elan_home() -> Option<PathBuf> {
    env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")))
}

fn lean_candidates(root: &Path, project_pin: Option<&str>) -> Vec<PathBuf> {
    if let Some(path) = env::var_os("PLUMB_LEAN_BIN") {
        return vec![path.into()];
    }
    let elan = elan_home();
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
                entry.path().join("bin/lean"),
            ));
        }
    }
    if let Some(path) = executable("lean") {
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
        .map(|p| p.join("bin/lean"))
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
    if env::var("PLUMB_LEAN_DISABLE").as_deref() == Ok("1") {
        return Err("Lean disabled by PLUMB_LEAN_DISABLE".into());
    }
    let probe = tempfile::tempdir().map_err(|e| e.to_string())?;
    for candidate in lean_candidates(root, project_pin) {
        let Ok(lean) = candidate.canonicalize() else {
            continue;
        };
        // Elan proxies are hardlinks or symlinks and cannot identify a selected compiler for caching.
        let proxy = lean.file_name().is_some_and(|s| s == "elan")
            || elan_home().is_some_and(|p| candidate.starts_with(p.join("bin")));
        let probe_dir = if proxy && env::var_os("PLUMB_LEAN_BIN").is_none() {
            probe.path()
        } else {
            root
        };
        let lake = env::var_os("PLUMB_LAKE_BIN")
            .map(PathBuf::from)
            .or_else(|| Some(candidate.with_file_name("lake")).filter(|p| p.exists()))
            .or_else(|| executable("lake"));
        let bwrap = executable("bwrap");
        let namespace = executable("unshare").filter(|_| Path::new("/usr/bin/setpriv").exists());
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
            .current_dir(probe_dir)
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
            .current_dir(probe_dir)
            .arg("--print-prefix")
            .output()
        else {
            continue;
        };
        if !prefix.status.success() {
            continue;
        }
        let Ok(lean) = Path::new(String::from_utf8_lossy(&prefix.stdout).trim())
            .join("bin/lean")
            .canonicalize()
        else {
            continue;
        };
        let lake = if env::var_os("PLUMB_LAKE_BIN").is_some() {
            lake
        } else {
            Some(lean.with_file_name("lake"))
                .filter(|p| p.exists())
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
        let backend = Backend {
            namespace,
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
        let source = concat!(
            include_str!("../VerifyKernel.lean"),
            "\nexample : (1 : Rat) = 1 := by decide +kernel\n"
        );
        fs::write(probe.path().join("Probe.lean"), source).map_err(|e| e.to_string())?;
        if !backend
            .command(&backend.lean, probe.path(), false, None)
            .arg("Probe.lean")
            .output()
            .is_ok_and(|o| o.status.success())
        {
            continue;
        }
        if !proxy {
            save(cache, &key, &backend);
        }
        return Ok(backend);
    }
    Err("Install Lean 4 with elan or set PLUMB_LEAN_BIN, then run `plumb doctor --lean`.".into())
}

pub fn doctor(root: &Path) -> serde_json::Value {
    let cache_status = private_cache_status(root, false);
    let olean_cache =
        super::olean_cache::location(cache_status.as_ref().ok().map(PathBuf::as_path));
    let olean_status = super::olean_cache::status(root, olean_cache.as_deref(), false);
    let backend = discover(root, None, None);
    let toolchain = backend
        .as_ref()
        .ok()
        .and_then(super::olean_cache::toolchain_version);
    serde_json::json!({
        "available": backend.is_ok(),
        "backend": backend.as_ref().ok(),
        "detail": backend.as_ref().err(),
        "elan": executable("elan").or_else(|| elan_home().map(|p| p.join("bin/elan")).filter(|p| p.is_file())),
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

impl Backend {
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
        } else if sandbox
            && cfg!(target_os = "macos")
            && Path::new("/usr/bin/sandbox-exec").is_file()
        {
            let mut c = Command::new("/usr/bin/sandbox-exec");
            c.arg("-D")
                .arg(format!("STAGE={}", dir.display()))
                .arg("-D")
                .arg(format!("TOOLS={}", bin.parent().unwrap().display()))
                .arg("-D")
                .arg(format!(
                    "OUTPUT={}",
                    writable.unwrap_or(Path::new("/dev/null")).display()
                ));
            let mut policy = String::from(
                r#"(version 1)(deny default)(allow process*)(allow sysctl-read)(allow mach-lookup)(allow file-read* (subpath "/System")(subpath "/usr")(subpath "/bin")(subpath "/Library/Apple")(subpath "/dev")(subpath (param "TOOLS"))(subpath (param "STAGE"))"#,
            );
            for (i, path) in extra_ro.iter().enumerate() {
                c.arg("-D").arg(format!("OLEAN{i}={}", path.display()));
                policy.push_str(&format!(r#"(subpath (param "OLEAN{i}"))"#));
            }
            policy.push_str(r#")(allow file-write* (subpath (param "OUTPUT")))"#);
            c.arg("-p").arg(policy).arg(exe);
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

#[cfg(all(test, unix))]
mod tests {
    use super::*;
    use std::os::unix::fs::PermissionsExt;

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
    fn cache_allows_home_dotfiles_git_but_rejects_project_repos_and_open_modes() {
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
