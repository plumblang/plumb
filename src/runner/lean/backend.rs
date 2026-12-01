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
fn temp_cache() -> Option<PathBuf> {
    use std::os::unix::fs::MetadataExt;
    let uid = tempfile::tempfile().ok()?.metadata().ok()?.uid();
    Some(env::temp_dir().join(format!("plumb-lean-cache-{uid}")))
}

#[cfg(not(unix))]
fn temp_cache() -> Option<PathBuf> {
    env::var_os("LOCALAPPDATA").map(|d| PathBuf::from(d).join("plumb/lean-cache"))
}

#[cfg(not(unix))]
pub(super) fn private_cache(_root: &Path) -> Option<PathBuf> {
    None
}

#[cfg(unix)]
pub(super) fn private_cache(root: &Path) -> Option<PathBuf> {
    use std::os::unix::fs::{DirBuilderExt, MetadataExt};
    let root = root.canonicalize().ok()?;
    let path = cache_location()?;
    if !path.is_absolute() {
        return None;
    }
    let existing = path.ancestors().find(|p| p.exists())?;
    let suffix = path.strip_prefix(existing).ok()?;
    if suffix
        .components()
        .any(|c| !matches!(c, std::path::Component::Normal(_)))
    {
        return None;
    }
    let path = existing.canonicalize().ok()?.join(suffix);
    if path.starts_with(&root) || path.ancestors().any(|dir| dir.join(".git").exists()) {
        return None;
    }
    fs::DirBuilder::new()
        .recursive(true)
        .mode(0o700)
        .create(&path)
        .ok()?;
    let path = path.canonicalize().ok()?;
    let metadata = path.metadata().ok()?;
    let uid = tempfile::tempfile().ok()?.metadata().ok()?.uid();
    if metadata.uid() != uid
        || path.ancestors().any(|dir| dir.join(".git").exists())
        || path.starts_with(&root)
        || path.metadata().ok()?.mode() & 0o077 != 0
    {
        return None;
    }
    Some(path)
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

fn lean_candidates(root: &Path, project_pin: Option<&str>) -> Result<Vec<PathBuf>, String> {
    if let Some(path) = env::var_os("PLUMB_LEAN_BIN") {
        return Ok(vec![path.into()]);
    }
    let elan = env::var_os("ELAN_HOME")
        .map(PathBuf::from)
        .or_else(|| env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan")));
    let mut installed = Vec::new();
    let pin = match fs::read_to_string(root.join("lean-toolchain")) {
        Ok(pin) if project_pin.is_some_and(|p| p.trim() != pin.trim()) => {
            return Err("workspace and Lake project request different Lean toolchains".into());
        }
        Ok(pin) => Some(pin.trim().replace('/', "--").replace(':', "---")),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
            project_pin.map(|p| p.trim().replace('/', "--").replace(':', "---"))
        }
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
        let matching = pin.as_deref().is_none_or(|p| {
            p.strip_prefix("leanprover--lean4---v")
                .is_some_and(|v| Some(v) == version)
        });
        if matching {
            let components = version
                .and_then(|s| {
                    s.split('.')
                        .map(str::parse::<u32>)
                        .collect::<Result<Vec<_>, _>>()
                        .ok()
                })
                .unwrap_or_default();
            installed.push((components, path));
        }
    }
    installed.sort_by(|a, b| b.cmp(a));
    installed.dedup();
    let mut paths: Vec<_> = installed.into_iter().map(|(_, p)| p).collect();
    if pin.is_none() {
        paths.extend(elan.map(|p| p.join("bin/lean")));
    }
    Ok(paths)
}

pub(super) fn discover(
    root: &Path,
    cache: Option<&Path>,
    project_pin: Option<&str>,
) -> Result<Backend, String> {
    if env::var("PLUMB_LEAN_DISABLE").as_deref() == Ok("1") {
        return Err("Lean disabled by PLUMB_LEAN_DISABLE".into());
    }
    for candidate in lean_candidates(root, project_pin)? {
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
        let namespace = executable("unshare").filter(|_| Path::new("/usr/bin/setpriv").exists());
        let key = sha256_hex(
            format!(
                "backend-v4:{:?}",
                (
                    &candidate,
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
        let probe = tempfile::tempdir().map_err(|e| e.to_string())?;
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
    Err("Install a Lean 4 toolchain with elan or set PLUMB_LEAN_BIN".into())
}

pub fn doctor(root: &Path) -> serde_json::Value {
    let backend = discover(root, None, None);
    serde_json::json!({"available":backend.is_ok(),"backend":backend.as_ref().ok(),"detail":backend.as_ref().err(),"elan":executable("elan").or_else(||env::var_os("HOME").map(|h|PathBuf::from(h).join(".elan/bin/elan")).filter(|p|p.is_file())),"cache":cache_location()})
}

impl Backend {
    pub(super) fn command(
        &self,
        exe: &Path,
        dir: &Path,
        sandbox: bool,
        writable: Option<&Path>,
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
            .arg(exe);
            c
        } else if sandbox
            && cfg!(target_os = "macos")
            && Path::new("/usr/bin/sandbox-exec").is_file()
        {
            let mut c = Command::new("/usr/bin/sandbox-exec");
            c.arg("-D").arg(format!("STAGE={}",dir.display())).arg("-D").arg(format!("TOOLS={}",bin.parent().unwrap().display()))
                .arg("-D").arg(format!("OUTPUT={}",writable.unwrap_or(Path::new("/dev/null")).display()))
                .args(["-p",r#"(version 1)(deny default)(allow process*)(allow sysctl-read)(allow mach-lookup)(allow file-read* (subpath "/System")(subpath "/usr")(subpath "/bin")(subpath "/Library/Apple")(subpath "/dev")(subpath (param "TOOLS"))(subpath (param "STAGE")))(allow file-write* (subpath (param "OUTPUT")))"#]).arg(exe);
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
