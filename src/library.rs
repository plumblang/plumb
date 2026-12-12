use super::{CliError, Out, emit_static_error, print_json};
use clap::Subcommand;
use plumb::loader::library;
use std::path::{Path, PathBuf};

#[derive(Subcommand)]
pub(super) enum Action {
    /// Share a locked vendor/<namespace>/ subtree and its dependencies as a deterministic tar.
    Pack {
        namespace: String,
        /// New file to create (default <namespace>.tar).
        #[arg(long)]
        out: Option<PathBuf>,
    },
    /// Copy a library from a local locked workspace or tar. Never replaces existing pins.
    Add {
        namespace: String,
        /// Local folder containing plumb.lock, or tar created by 'plumb library pack'.
        source: PathBuf,
        /// Check the entire tar against a trusted SHA-256 digest before parsing it.
        #[arg(long, value_name = "hex")]
        sha256: Option<String>,
    },
    /// Verify and list module imports, documentation, declarations and data.
    List {
        /// Only this namespace and its dependencies.
        namespace: Option<String>,
        /// Inspect a locked folder or tar before installing (default current folder).
        #[arg(long, default_value = ".")]
        from: PathBuf,
        /// Check the entire tar against a trusted SHA-256 digest before parsing it.
        #[arg(long, value_name = "hex")]
        sha256: Option<String>,
    },
}

pub(super) fn run(json: bool, action: Action) -> Result<(), CliError> {
    let root = Path::new(".");
    let (result, message) = match action {
        Action::Pack { namespace, out } => {
            let path = out.unwrap_or_else(|| PathBuf::from(format!("{namespace}.tar")));
            (
                library::pack(root, &namespace, &path),
                format!("Packed {}", path.display()),
            )
        }
        Action::Add {
            namespace,
            source,
            sha256,
        } => (
            library::add(root, &namespace, &source, sha256.as_deref()),
            "Pinned library files in vendor/ and plumb.lock. No referee was admitted.".into(),
        ),
        Action::List {
            namespace,
            from,
            sha256,
        } => (
            library::list(&from, namespace.as_deref(), sha256.as_deref()),
            "Verified library files. Audit authority comes from a separately reviewed local scope."
                .into(),
        ),
    };
    let report = result
        .map_err(|e| emit_static_error(json, None, e.into(), None, false, &mut Out::Stdout))?;
    if json {
        return print_json(&report);
    }
    println!("{message}");
    if let Some(digest) = report.archive_sha256 {
        println!("Archive SHA-256  {digest}");
    }
    if report.modules.is_empty() {
        println!("No libraries found. Use `plumb library add <namespace> <folder-or-tar>`.");
    }
    for (name, module) in report.modules {
        println!(
            "  import {name}  ({}  {})",
            module.path,
            &module.sha256[..12]
        );
        if !module.description.is_empty() {
            println!("    {}", module.description.replace(char::is_control, " "));
        }
        if !module.declarations.is_empty() {
            println!("    declares {}", module.declarations.join(", "));
        }
        if !module.imports.is_empty() {
            println!("    imports {}", module.imports.join(", "));
        }
    }
    for (path, data) in report.artifacts {
        println!(
            "  {path}  ({} bytes  {})",
            data.byte_length,
            &data.sha256[..12]
        );
    }
    Ok(())
}
