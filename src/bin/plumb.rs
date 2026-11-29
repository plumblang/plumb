use clap::{Parser, Subcommand, ValueEnum};
use plumb::bridges::BridgeRegistry;
use plumb::catalogue::load_catalogue;
use plumb::check::{MemoryStore, check};
use plumb::evaluate::CheckerRegistry;
use plumb::evaluate::lean::claim_goal_sha256;
use plumb::report::{render_terminal_summary, render_trace};
use plumb::runner::{load_receipt, run_audit, run_compare, validate_catalogue_dir};
use plumb::syntax::diag::{Code, Severity, render as render_diag};
use plumb::syntax::elab::elaborate;
use plumb::syntax::parser::{format as format_module, parse};
use plumb::syntax::resolve::resolve_modules;
use plumb::syntax::span::SourceFile;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

#[derive(Parser)]
#[command(
    name = "plumb",
    version,
    about = "Top-down verifier for physical correspondence, observational constraints, and explicit assumption lineage"
)]
struct Cli {
    #[arg(long, global = true, default_value = "catalogue")]
    catalogue: PathBuf,

    #[arg(long, global = true)]
    json: bool,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    #[command(alias = "audit", about = "Evaluate a RunSpec or check a .plumb module")]
    Check {
        target: PathBuf,
        #[arg(long)]
        out: Option<PathBuf>,
    },
    #[command(about = "Format a .plumb module into canonical layout")]
    Fmt {
        target: PathBuf,
        #[arg(long)]
        check: bool,
    },
    #[command(about = "Explain a Plumb diagnostic code (e.g. P0312)")]
    Explain { code: String },
    #[command(about = "Print the full transitive assumption and bias chain for a receipt")]
    Trace {
        receipt: PathBuf,
        obligation: Option<String>,
    },
    #[command(about = "List registered catalogue entries, scopes, bridges, or checkers")]
    List {
        #[arg(value_enum)]
        kind: ListKind,
    },
    #[command(
        alias = "describe",
        about = "Inspect a catalogue entry, scope, bridge, or receipt"
    )]
    Show { target: String },
    #[command(about = "Validate catalogue integrity, schemas, duplicate keys, and pinned hashes")]
    Validate { path: Option<PathBuf> },
    #[command(alias = "diff", about = "Run the comparability gate on two receipts")]
    Compare { left: PathBuf, right: PathBuf },
    #[command(
        name = "export-lean",
        about = "Export canonical goal digests and Lean 4 certificate stubs for a .plumb module"
    )]
    ExportLean {
        target: PathBuf,
        #[arg(long)]
        claim: Option<String>,
    },
}

#[derive(Clone, Copy, ValueEnum)]
enum ListKind {
    Entries,
    Scopes,
    Bridges,
    Checkers,
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match dispatch(cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err((code, msg)) => {
            if !msg.is_empty() {
                eprintln!("error: {msg}");
            }
            ExitCode::from(code as u8)
        }
    }
}

fn dispatch(cli: Cli) -> Result<(), (i32, String)> {
    match cli.command {
        Commands::Check { target, out } => {
            if target.extension().and_then(|s| s.to_str()) == Some("plumb") {
                let text = fs::read_to_string(&target)
                    .map_err(|e| (2, format!("cannot read `{}`: {e}", target.display())))?;
                let file = SourceFile::new(target.display().to_string(), text);
                let store = load_nearby_artifacts(&target);
                let report = check(std::slice::from_ref(&file), &store);
                let has_errors = report
                    .diagnostics
                    .iter()
                    .any(|d| d.severity == Severity::Error);
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&report).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    for d in &report.diagnostics {
                        eprint!("{}", render_diag(d, std::slice::from_ref(&file)));
                    }
                    if !has_errors {
                        println!(
                            "plumb check  file={}  ir={}  findings={}",
                            target.display(),
                            &report.ir_sha256[..12.min(report.ir_sha256.len())],
                            report.findings.len()
                        );
                        for (name, finding) in &report.findings {
                            println!(
                                "  - {:<32} {}  [checker={}]",
                                name,
                                finding.disposition.class_key(),
                                finding.checker_id.as_deref().unwrap_or("none")
                            );
                        }
                    }
                }
                if has_errors {
                    return Err((2, String::new()));
                }
                return Ok(());
            }

            let receipt = run_audit(&cli.catalogue, &target, out.as_deref())
                .map_err(|e| (e.exit_code(), e.to_string()))?;
            if cli.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&receipt).map_err(|e| (3, e.to_string()))?
                );
            } else {
                print!("{}", render_terminal_summary(&receipt.body));
                if let Some(dir) = out {
                    println!("\nreceipt written: {}", dir.join("receipt.json").display());
                }
            }
            Ok(())
        }
        Commands::Fmt {
            target,
            check: check_only,
        } => {
            let text = fs::read_to_string(&target)
                .map_err(|e| (2, format!("cannot read `{}`: {e}", target.display())))?;
            let file = SourceFile::new(target.display().to_string(), text.clone());
            let parsed = parse(&file);
            if parsed
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error)
            {
                for d in &parsed.diagnostics {
                    eprint!("{}", render_diag(d, std::slice::from_ref(&file)));
                }
                return Err((2, String::new()));
            }
            let formatted = format_module(&parsed.module, &file);
            if check_only {
                if formatted != text {
                    return Err((
                        2,
                        format!("`{}` is not canonically formatted", target.display()),
                    ));
                }
                if !cli.json {
                    println!("plumb fmt ok  {}", target.display());
                }
            } else {
                fs::write(&target, &formatted)
                    .map_err(|e| (3, format!("cannot write `{}`: {e}", target.display())))?;
            }
            Ok(())
        }
        Commands::Explain { code } => {
            let norm = code.trim().to_ascii_uppercase();
            let Some(found) = Code::ALL.iter().copied().find(|c| c.as_str() == norm) else {
                let valid: Vec<String> = Code::ALL.iter().map(|c| c.as_str()).collect();
                return Err((
                    2,
                    format!(
                        "unknown diagnostic code `{code}`. Known codes: {}",
                        valid.join(", ")
                    ),
                ));
            };
            if cli.json {
                let payload = serde_json::json!({
                    "code": found.as_str(),
                    "explanation": found.explanation(),
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&payload).map_err(|e| (3, e.to_string()))?
                );
            } else {
                println!("{}: {}", found.as_str(), found.explanation());
            }
            Ok(())
        }
        Commands::Trace {
            receipt,
            obligation,
        } => {
            let loaded = load_receipt(&receipt).map_err(|e| (e.exit_code(), e.to_string()))?;
            if cli.json {
                let mut map = serde_json::Map::new();
                for (oid, f) in &loaded.body.findings {
                    if let Some(ref filter) = obligation
                        && oid != filter
                    {
                        continue;
                    }
                    map.insert(
                        oid.clone(),
                        serde_json::to_value(&f.assumptions).map_err(|e| (3, e.to_string()))?,
                    );
                }
                println!(
                    "{}",
                    serde_json::to_string_pretty(&map).map_err(|e| (3, e.to_string()))?
                );
            } else {
                print!("{}", render_trace(&loaded, obligation.as_deref()));
            }
            Ok(())
        }
        Commands::List { kind } => match kind {
            ListKind::Bridges => {
                let reg = BridgeRegistry::builtin();
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&reg.list())
                            .map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    for b in reg.list() {
                        println!("{:<44} {}", b.id, b.summary);
                    }
                }
                Ok(())
            }
            ListKind::Checkers => {
                let reg = CheckerRegistry::builtin();
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&reg.list())
                            .map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    for c in reg.list() {
                        println!("{:<28} [{:?}] {}", c.id, c.evidence_method, c.summary);
                    }
                }
                Ok(())
            }
            ListKind::Entries => {
                let cat = load_catalogue(&cli.catalogue).map_err(|e| (2, e.to_string()))?;
                if cli.json {
                    let list: Vec<_> = cat.entries.values().collect();
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&list).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    for (eref, entry) in &cat.entries {
                        println!(
                            "{}@v{:<4} {:<12} {}",
                            eref.id, eref.revision, entry.domain, entry.summary
                        );
                    }
                }
                Ok(())
            }
            ListKind::Scopes => {
                let cat = load_catalogue(&cli.catalogue).map_err(|e| (2, e.to_string()))?;
                if cli.json {
                    let list: Vec<_> = cat.scopes.values().collect();
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&list).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    for ((id, rev), scope) in &cat.scopes {
                        println!(
                            "{}@v{:<4} ({} obligations) {}",
                            id,
                            rev,
                            scope.obligations.len(),
                            scope.description
                        );
                    }
                }
                Ok(())
            }
        },
        Commands::Show { target } => {
            let as_path = PathBuf::from(&target);
            if as_path.exists() && as_path.is_file() {
                let receipt = load_receipt(&as_path).map_err(|e| (e.exit_code(), e.to_string()))?;
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&receipt).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    print!("{}", render_terminal_summary(&receipt.body));
                }
                return Ok(());
            }

            let bridges = BridgeRegistry::builtin();
            if let Some(b) = bridges.get(&target) {
                println!(
                    "{}",
                    serde_json::to_string_pretty(b).map_err(|e| (3, e.to_string()))?
                );
                return Ok(());
            }

            let cat = load_catalogue(&cli.catalogue).map_err(|e| (2, e.to_string()))?;
            if let Some((_, entry)) = cat
                .entries
                .iter()
                .find(|(k, _)| k.id == target || format!("{}@v{}", k.id, k.revision) == target)
            {
                println!(
                    "{}",
                    serde_json::to_string_pretty(entry).map_err(|e| (3, e.to_string()))?
                );
                return Ok(());
            }
            if let Some((_, scope)) = cat
                .scopes
                .iter()
                .find(|((id, rev), _)| id == &target || format!("{id}@v{rev}") == target)
            {
                println!(
                    "{}",
                    serde_json::to_string_pretty(scope).map_err(|e| (3, e.to_string()))?
                );
                return Ok(());
            }

            Err((
                2,
                format!(
                    "unknown target `{target}`. Run `plumb list entries`, `plumb list scopes`, or `plumb list bridges`."
                ),
            ))
        }
        Commands::Validate { path } => {
            let root = path.unwrap_or(cli.catalogue);
            let cat = validate_catalogue_dir(&root).map_err(|e| (e.exit_code(), e.to_string()))?;
            if cli.json {
                let summary = serde_json::json!({
                    "status": "valid",
                    "root": root,
                    "entries": cat.entries.len(),
                    "scopes": cat.scopes.len(),
                    "artifacts": cat.artifacts.len(),
                    "axes": cat.axes.len(),
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&summary).map_err(|e| (3, e.to_string()))?
                );
            } else {
                println!(
                    "plumb validate ok  entries={}  scopes={}  artifacts={}  axes={}",
                    cat.entries.len(),
                    cat.scopes.len(),
                    cat.artifacts.len(),
                    cat.axes.len()
                );
            }
            Ok(())
        }
        Commands::Compare { left, right } => {
            let verdicts =
                run_compare(&left, &right).map_err(|e| (e.exit_code(), e.to_string()))?;
            if cli.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&verdicts).map_err(|e| (3, e.to_string()))?
                );
            } else {
                for v in verdicts {
                    println!("{v:?}");
                }
            }
            Ok(())
        }
        Commands::ExportLean { target, claim } => {
            let text = fs::read_to_string(&target)
                .map_err(|e| (2, format!("cannot read `{}`: {e}", target.display())))?;
            let file = SourceFile::new(target.display().to_string(), text);
            let parsed = parse(&file);
            if parsed
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error)
            {
                for d in &parsed.diagnostics {
                    eprint!("{}", render_diag(d, std::slice::from_ref(&file)));
                }
                return Err((2, String::new()));
            }
            let (resolved, resolve_diags) = resolve_modules(&[parsed.module]);
            if resolve_diags.iter().any(|d| d.severity == Severity::Error) {
                for d in &resolve_diags {
                    eprint!("{}", render_diag(d, std::slice::from_ref(&file)));
                }
                return Err((2, String::new()));
            }
            let store = MemoryStore::default();
            let (elaborated, elab_diags) = elaborate(resolved, std::slice::from_ref(&file), &store);
            if elab_diags.iter().any(|d| d.severity == Severity::Error) {
                for d in &elab_diags {
                    eprint!("{}", render_diag(d, std::slice::from_ref(&file)));
                }
                return Err((2, String::new()));
            }
            if let Some(ref only) = claim
                && !elaborated.resolved.claims.contains_key(only)
            {
                return Err((
                    2,
                    format!("unknown claim `{only}` in `{}`", target.display()),
                ));
            }
            let mut exports = Vec::new();
            for (name, c) in &elaborated.resolved.claims {
                if let Some(ref only) = claim
                    && only != name
                {
                    continue;
                }
                let goal_sha256 = claim_goal_sha256(&elaborated, c);
                exports.push(serde_json::json!({
                    "claim": name,
                    "theorem": format!("Plumb.Export.{name}"),
                    "goal_sha256": goal_sha256,
                }));
            }
            if cli.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&exports).map_err(|e| (3, e.to_string()))?
                );
            } else {
                for item in exports {
                    println!(
                        "{}  goal_sha256={}",
                        item["claim"].as_str().unwrap_or(""),
                        item["goal_sha256"].as_str().unwrap_or("")
                    );
                }
            }
            Ok(())
        }
    }
}

fn load_nearby_artifacts(target: &std::path::Path) -> MemoryStore {
    let mut store = MemoryStore::default();
    let mut dirs = Vec::new();
    if let Some(parent) = target.parent() {
        dirs.push(parent.join("data"));
        if let Some(grand) = parent.parent() {
            dirs.push(grand.join("data"));
        }
    }
    dirs.push(PathBuf::from("examples/data"));
    for dir in dirs {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_file()
                && let Ok(bytes) = fs::read(&path)
            {
                let digest = plumb::evidence::sha256_hex(&bytes);
                store.insert(digest, bytes);
            }
        }
    }
    store
}
