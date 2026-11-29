use clap::{Parser, Subcommand, ValueEnum};
use plumb::bridges::BridgeRegistry;
use plumb::catalogue::load_catalogue;
use plumb::evaluate::CheckerRegistry;
use plumb::report::{render_terminal_summary, render_trace};
use plumb::runner::{load_receipt, run_audit, run_compare, validate_catalogue_dir};
use plumb::syntax::{SyntaxVariant, elaborate_module, parse_plumb};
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
    #[command(
        alias = "audit",
        about = "Evaluate a RunSpec or parse-check a .plumb module"
    )]
    Check {
        target: PathBuf,
        #[arg(long)]
        out: Option<PathBuf>,
        #[arg(long, value_enum, default_value = "clause")]
        syntax: CliSyntaxVariant,
    },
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
}

#[derive(Clone, Copy, ValueEnum)]
enum ListKind {
    Entries,
    Scopes,
    Bridges,
    Checkers,
}

#[derive(Clone, Copy, ValueEnum)]
enum CliSyntaxVariant {
    Clause,
    Pipeline,
    Record,
}

impl From<CliSyntaxVariant> for SyntaxVariant {
    fn from(v: CliSyntaxVariant) -> Self {
        match v {
            CliSyntaxVariant::Clause => SyntaxVariant::Clause,
            CliSyntaxVariant::Pipeline => SyntaxVariant::Pipeline,
            CliSyntaxVariant::Record => SyntaxVariant::Record,
        }
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match dispatch(cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err((code, msg)) => {
            eprintln!("error: {msg}");
            ExitCode::from(code as u8)
        }
    }
}

fn dispatch(cli: Cli) -> Result<(), (i32, String)> {
    match cli.command {
        Commands::Check {
            target,
            out,
            syntax,
        } => {
            if target.extension().and_then(|s| s.to_str()) == Some("plumb") {
                let src = fs::read_to_string(&target)
                    .map_err(|e| (2, format!("cannot read `{}`: {e}", target.display())))?;
                let module = parse_plumb(&src, syntax.into())
                    .map_err(|e| (2, format!("{}:{e}", target.display())))?;
                let elaborated = elaborate_module(&module);
                if cli.json {
                    let payload = serde_json::json!({
                        "module": module,
                        "elaborated": elaborated,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    println!(
                        "plumb syntax ok  file={}  variant={:?}  items={}  obligations={}",
                        target.display(),
                        module.variant,
                        module.items.len(),
                        elaborated.findings.len()
                    );
                    for item in &module.items {
                        println!("  - {:<14} {}", item.kind_label(), item.name());
                    }
                    if !elaborated.findings.is_empty() {
                        println!("\nelaboration:");
                        for f in &elaborated.findings {
                            println!(
                                "  * {:<24} {:?}  assumptions={:?}  biases={}",
                                f.name,
                                f.disposition,
                                f.assumptions,
                                f.bias_stack.len()
                            );
                        }
                    }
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
    }
}
