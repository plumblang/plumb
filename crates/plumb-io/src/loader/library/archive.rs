use super::*;
use sha2::{Digest, Sha256};
use std::io::{BufReader, Read, Seek};

struct HashWriter<'a> {
    file: &'a mut fs::File,
    hash: Sha256,
}

impl<'a> HashWriter<'a> {
    fn new(file: &'a mut fs::File) -> Self {
        Self {
            file,
            hash: Sha256::new(),
        }
    }

    fn digest(self) -> String {
        format!("{:x}", self.hash.finalize())
    }
}

impl Write for HashWriter<'_> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let n = self.file.write(bytes)?;
        self.hash.update(&bytes[..n]);
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.file.flush()
    }
}

// No extended headers, links, device nodes, ownership, executable modes or archive-controlled extraction.
pub(super) fn write<'a>(
    path: &Path,
    lock: &Lockfile,
    files: impl Iterator<Item = (&'a str, &'a [u8])>,
) -> Result<String, LoaderError> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let mut tmp = io_at(path, temporary_output(parent))?;
    let mut archive = tar::Builder::new(HashWriter::new(tmp.as_file_mut()));
    let mut append = |name: &str, bytes: &[u8]| {
        let mut header = tar::Header::new_ustar();
        header.set_mode(0o644);
        header.set_uid(0);
        header.set_gid(0);
        header.set_mtime(0);
        header.set_size(bytes.len() as u64);
        header.set_entry_type(tar::EntryType::Regular);
        header
            .set_path(name)
            .map_err(|e| invalid(format!("cannot archive `{name}`: {e}")))?;
        header.set_cksum();
        io_at(path, archive.append(&header, bytes))
    };
    append(WORKSPACE_LOCK, &lock_bytes(lock))?;
    for (name, bytes) in files {
        append(name, bytes)?;
    }
    let digest = io_at(path, archive.into_inner())?.digest();
    io_at(path, tmp.as_file().sync_all())?;
    tmp.persist_noclobber(path).map_err(|e| {
        if e.error.kind() == io::ErrorKind::AlreadyExists {
            invalid(format!(
                "refusing to overwrite `{}`. Choose a new --out path.",
                path.display()
            ))
        } else {
            LoaderError::Io {
                path: path.into(),
                source: e.error,
            }
        }
    })?;
    Ok(digest)
}

pub(super) fn read(
    path: &Path,
    expected_sha256: Option<&str>,
) -> Result<(tempfile::TempDir, String), LoaderError> {
    if expected_sha256.is_some_and(|s| s.len() != 64 || !s.bytes().all(|b| b.is_ascii_hexdigit())) {
        return Err(invalid("--sha256 requires exactly 64 hexadecimal digits"));
    }
    // Parse only the private snapshot. The source can change even through an open handle.
    let file = io_at(path, fs::File::open(path))?;
    let len = io_at(path, file.metadata())?.len();
    let mut snapshot = io_at(path, tempfile::tempfile())?;
    let mut writer = HashWriter::new(&mut snapshot);
    if io_at(
        path,
        io::copy(&mut file.take(len.saturating_add(1)), &mut writer),
    )? != len
    {
        return Err(invalid("library tar changed size while being read"));
    }
    let digest = writer.digest();
    if let Some(expected) = expected_sha256
        && !digest.eq_ignore_ascii_case(expected)
    {
        return Err(invalid(format!(
            "archive SHA-256 mismatch for `{}` (expected {expected}, got {digest})",
            path.display()
        )));
    }
    io_at(path, snapshot.rewind())?;
    Ok((unpack(path, snapshot)?, digest))
}

fn unpack(path: &Path, file: fs::File) -> Result<tempfile::TempDir, LoaderError> {
    let bad =
        |error: io::Error| invalid(format!("invalid library tar `{}`: {error}", path.display()));
    let mut archive = tar::Archive::new(BufReader::new(file));
    let tmp = staging(&std::env::temp_dir())?;
    let mut expected = BTreeMap::new();
    for (index, item) in archive.entries().map_err(bad)?.raw(true).enumerate() {
        let mut entry = item.map_err(bad)?;
        let header = entry.header();
        let name = String::from_utf8(header.path_bytes().into_owned())
            .map_err(|_| invalid("non-UTF-8 library tar path"))?;
        if !header.entry_type().is_file()
            || header.link_name_bytes().is_some()
            || header.mode().map_err(bad)? & 0o111 != 0
        {
            return Err(invalid(format!(
                "only regular, non-executable files are allowed in a library tar: `{name}`"
            )));
        }
        let dest = tmp.path().join(&name);
        if index == 0 {
            if name != WORKSPACE_LOCK {
                return Err(invalid(
                    "expected plumb.lock first in the library tar. Use `plumb library pack`.",
                ));
            }
            let mut bytes = Vec::new();
            entry.read_to_end(&mut bytes).map_err(bad)?;
            let lock: Lockfile = parse_json_strict(&bytes, WORKSPACE_LOCK)?;
            if lock.schema_version != LOCK_SCHEMA {
                return Err(LoaderError::SchemaVersion(lock.schema_version));
            }
            for (file, len) in lock
                .modules
                .values()
                .map(|m| (&m.path, m.byte_length))
                .chain(lock.artifacts.values().map(|a| (&a.path, a.byte_length)))
            {
                path_owner(file)?;
                if expected.insert(file.clone(), len).is_some() {
                    return Err(invalid(format!("duplicate path `{file}` in library lock")));
                }
            }
            io_at(&dest, fs::write(&dest, bytes))?;
            continue;
        }
        path_owner(&name)?;
        if expected.remove(&name) != Some(entry.size()) {
            return Err(invalid(format!(
                "unexpected, duplicate or wrong-sized library tar entry `{name}`"
            )));
        }
        io_at(
            &dest,
            fs::create_dir_all(dest.parent().expect("library subtree")),
        )?;
        let mut output = io_at(&dest, fs::File::create_new(&dest))?;
        let copied = io::copy(&mut entry, &mut output).map_err(bad)?;
        if copied != entry.size() {
            return Err(invalid(format!("truncated library tar entry `{name}`")));
        }
    }
    if let Some((name, _)) = expected.first_key_value() {
        return Err(invalid(format!("library tar is missing `{name}`")));
    }
    let mut tail = archive.into_inner();
    let mut buffer = [0; 8192];
    let mut padding = 0u64;
    loop {
        let n = tail.read(&mut buffer).map_err(bad)?;
        if n == 0 {
            break;
        }
        if buffer[..n].iter().any(|b| *b != 0) {
            return Err(invalid("trailing data after library tar"));
        }
        padding += n as u64;
    }
    // The iterator consumes the first zero header. A tar ends in two full zero blocks.
    if padding == 0 || !padding.is_multiple_of(512) {
        return Err(invalid("truncated library tar terminator"));
    }
    Ok(tmp)
}
