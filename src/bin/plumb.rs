use clap::{Parser, Subcommand, ValueEnum};
use plumb::evaluate::CheckerRegistry;
use plumb::report::{
    render_compare_verdicts, render_receipt_summary, render_terminal_summary, render_trace,
};
use plumb::runner::{
    RunOptions, RunnerError, check_lock_dir, default_std_root, doc, load_receipt, lock_dir,
    run_audit_with_options, run_check_with_options, run_compare, run_parity_with_cache,
    validate_dir_with_cache, write_diagnostics_atomic,
};
use plumb::syntax::diag::{Code, Severity, render as render_diag};
use plumb::syntax::parser::{format as format_module, parse};
use plumb::syntax::span::SourceFile;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

#[derive(Subcommand)]
enum LeanAction {
    Goal {
        target: PathBuf,
        #[arg(long)]
        claim: Option<String>,
    },
    Init {
        target: PathBuf,
        #[arg(long)]
        claim: String,
        #[arg(long)]
        force: bool,
    },
}

#[derive(Parser)]
#[command(
    name = "plumb",
    version,
    about = "Formal verification language for empirical and theoretical physics"
)]
struct Cli {
    #[arg(long, global = true)]
    json: bool,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand)]
enum Commands {
    #[command(about = "Check a .plumb module and optionally write an atomic receipt")]
    Check {
        #[arg(long)]
        no_cache: bool,
        target: PathBuf,
        #[arg(long)]
        out: Option<PathBuf>,
        #[arg(long)]
        std: Option<PathBuf>,
        #[arg(long)]
        parent: Option<PathBuf>,
    },
    #[command(about = "Audit a theory against a frozen library scope")]
    Audit {
        /// Evaluate explicit thermodynamics bindings with this CLASS executable.
        #[arg(long, requires = "class_sha256", conflicts_with_all = ["witness", "fix"])]
        class: Option<PathBuf>,
        /// Expected SHA-256 of the reviewed executable.
        #[arg(long, requires = "class")]
        class_sha256: Option<String>,
        #[arg(long)]
        no_cache: bool,
        target: PathBuf,
        #[arg(long)]
        theory: String,
        #[arg(long)]
        scope: String,
        #[arg(long)]
        witness: Option<PathBuf>,
        #[arg(long)]
        fix: Option<PathBuf>,
        #[arg(long)]
        out: Option<PathBuf>,
        #[arg(long)]
        std: Option<PathBuf>,
        #[arg(long)]
        parent: Option<PathBuf>,
    },
    #[command(
        about = "Export exact per-block chi2 and log-likelihood at fixed parameter points for external MCMC/fitter parity checks"
    )]
    Parity {
        #[arg(long)]
        no_cache: bool,
        target: PathBuf,
        #[arg(long)]
        theory: String,
        #[arg(long)]
        scope: String,
        #[arg(long)]
        points: PathBuf,
        #[arg(long)]
        std: Option<PathBuf>,
    },
    #[command(about = "Format one or more .plumb modules into canonical layout")]
    Fmt {
        #[arg(required = true)]
        targets: Vec<PathBuf>,
        #[arg(long)]
        check: bool,
    },
    #[command(about = "Generate or verify exact-byte SHA-256 lockfile for modules and artifacts")]
    Lock {
        path: Option<PathBuf>,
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
    #[command(about = "List built-in verification methods")]
    List {
        #[arg(value_enum)]
        kind: ListKind,
    },
    #[command(about = "Inspect a receipt, verification method, or std module")]
    Show { target: String },
    #[command(
        about = "Validate locked .plumb modules, strict JSON data artifacts, and expectations"
    )]
    Validate {
        #[arg(long)]
        no_cache: bool,
        path: Option<PathBuf>,
    },
    #[command(about = "Run the comparability gate on two receipts")]
    Compare { left: PathBuf, right: PathBuf },
    #[command(about = "Inspect a Lean goal or create its proof source")]
    Lean {
        #[command(subcommand)]
        action: LeanAction,
    },
    #[command(about = "Inspect installed verification backends")]
    Doctor {
        #[arg(long)]
        lean: bool,
    },
    #[command(about = "Read, search, or export the built-in Plumb user guide")]
    Doc {
        topic: Option<String>,
        #[arg(long, conflicts_with_all = ["llms", "search", "topic"])]
        all: bool,
        #[arg(long, conflicts_with_all = ["all", "search", "topic"])]
        llms: bool,
        #[arg(long, conflicts_with_all = ["all", "llms", "topic"])]
        search: Option<String>,
    },
}

#[derive(Clone, Copy, ValueEnum)]
enum ListKind {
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
        Commands::Check {
            no_cache,
            target,
            out,
            std,
            parent,
        } => check_command(cli.json, target, std, out, parent, None, !no_cache),
        Commands::Audit {
            class,
            class_sha256,
            no_cache,
            target,
            theory,
            scope,
            witness,
            fix,
            parent,
            out,
            std,
        } => check_command(
            cli.json,
            target,
            std,
            out,
            parent,
            Some(AuditArgs {
                theory,
                scope,
                witness,
                fix,
                class: class.zip(class_sha256),
            }),
            !no_cache,
        ),
        Commands::Parity {
            no_cache,
            target,
            theory,
            scope,
            points,
            std,
        } => parity_command(cli.json, target, std, theory, scope, points, !no_cache),
        Commands::Fmt {
            targets,
            check: check_only,
        } => {
            let mut statuses = Vec::new();
            let mut needs_format = false;
            for target in &targets {
                let text = fs::read_to_string(target)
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
                let changed = formatted != text;
                if check_only && changed {
                    if !cli.json {
                        return Err((
                            2,
                            format!("`{}` is not canonically formatted", target.display()),
                        ));
                    }
                    needs_format = true;
                } else if !check_only && changed {
                    fs::write(target, &formatted)
                        .map_err(|e| (3, format!("cannot write `{}`: {e}", target.display())))?;
                } else if check_only && !cli.json {
                    println!("plumb fmt ok  {}", target.display());
                }
                if cli.json {
                    let status = match (changed, check_only) {
                        (false, _) => "unchanged",
                        (true, true) => "needs_formatting",
                        (true, false) => "formatted",
                    };
                    statuses.push(
                        serde_json::json!({"path": target.display().to_string(), "status": status}),
                    );
                }
            }
            if cli.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&serde_json::json!({"files": statuses}))
                        .map_err(|e| (3, e.to_string()))?
                );
            }
            if needs_format {
                return Err((2, String::new()));
            }
            Ok(())
        }
        Commands::Lock { path, check } => {
            let root = path.unwrap_or_else(|| PathBuf::from("."));
            let (lock_path, lock) = if check {
                check_lock_dir(&root)
            } else {
                lock_dir(&root)
            }
            .map_err(|e| (e.exit_code(), e.to_string()))?;
            if cli.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&lock).map_err(|e| (3, e.to_string()))?
                );
            } else if check {
                println!(
                    "plumb lock check ok  file={}  modules={}  artifacts={}",
                    lock_path.display(),
                    lock.modules.len(),
                    lock.artifacts.len()
                );
            } else {
                println!(
                    "plumb lock ok  file={}  modules={}  artifacts={}",
                    lock_path.display(),
                    lock.modules.len(),
                    lock.artifacts.len()
                );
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
                    print!("{}", render_receipt_summary(&receipt));
                }
                return Ok(());
            }

            let checkers = CheckerRegistry::builtin();
            if let Some(c) = checkers.get(&target) {
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(c).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    println!("{} [{:?}] {}", c.id, c.evidence_method, c.summary);
                }
                return Ok(());
            }

            if let Some(std_mod) = doc::find_std_module(&target) {
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&std_mod).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    print!("{}", std_mod.content);
                }
                return Ok(());
            }

            Err((
                2,
                format!(
                    "unknown target `{target}`. Pass a receipt path, a `std.<module>` name, or run `plumb list checkers`."
                ),
            ))
        }
        Commands::Validate { no_cache, path } => {
            let roots = match path {
                Some(p) => vec![p],
                None => {
                    let mut v: Vec<_> = default_std_root().into_iter().collect();
                    if PathBuf::from("examples").is_dir() {
                        v.push(PathBuf::from("examples"));
                    }
                    v
                }
            };
            let mut summaries = Vec::new();
            for root in roots {
                summaries.push(
                    validate_dir_with_cache(&root, !no_cache)
                        .map_err(|e| (e.exit_code(), e.to_string()))?,
                );
            }
            if cli.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&summaries).map_err(|e| (3, e.to_string()))?
                );
            } else {
                for summary in summaries {
                    println!(
                        "plumb validate ok  root={}  modules={}  artifacts={}  findings={}",
                        summary.root, summary.modules, summary.artifacts, summary.findings
                    );
                }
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
                print!("{}", render_compare_verdicts(&verdicts));
            }
            Ok(())
        }
        Commands::Doctor { lean } => {
            if !lean && !cli.json {
                println!(
                    "Plumb {}\nRun `plumb doctor --lean` to inspect the Lean backend and proof cache.",
                    env!("CARGO_PKG_VERSION")
                );
                return Ok(());
            }
            let status = plumb::runner::lean::doctor(
                &std::env::current_dir().map_err(|e| (2, e.to_string()))?,
            );
            if cli.json {
                println!(
                    "{}",
                    serde_json::to_string_pretty(&status).map_err(|e| (3, e.to_string()))?
                )
            } else {
                if let Some(b) = status["backend"].as_object() {
                    println!("{}", b["version"].as_str().unwrap_or(""));
                    for key in ["lean", "lake", "bwrap", "mode"] {
                        println!("{key}: {}", b[key].as_str().unwrap_or("unavailable"));
                    }
                } else {
                    println!(
                        "Lean unavailable: {}",
                        status["detail"].as_str().unwrap_or("")
                    );
                }
                println!("elan: {}", status["elan"].as_str().unwrap_or("unavailable"));
                match (
                    status["cache"].as_str(),
                    status["cache_active"].as_bool().unwrap_or(false),
                    status["cache_detail"].as_str(),
                ) {
                    (Some(path), true, _) => println!("cache: {path} (active)"),
                    (Some(path), false, Some(reason)) => {
                        println!("cache: {path} (disabled: {reason})")
                    }
                    (_, false, Some(reason)) => println!("cache: disabled ({reason})"),
                    (Some(path), false, None) => println!("cache: {path} (disabled)"),
                    (None, _, _) => println!("cache: unavailable"),
                }
            }
            Ok(())
        }
        Commands::Lean { action } => {
            match action {
                LeanAction::Goal { target, claim } => {
                    let goals = plumb::runner::lean::goals(&target, claim.as_deref())
                        .map_err(|e| (e.exit_code(), e.to_string()))?;
                    if cli.json {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&goals).map_err(|e| (3, e.to_string()))?
                        )
                    } else {
                        for goal in goals {
                            println!(
                                "-- {}\nabbrev PlumbChallenge.Target : Prop := {}",
                                goal.claim, goal.proposition
                            )
                        }
                    }
                }
                LeanAction::Init {
                    target,
                    claim,
                    force,
                } => {
                    let path = plumb::runner::lean::init(&target, &claim, force)
                        .map_err(|e| (e.exit_code(), e.to_string()))?;
                    if cli.json {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(
                                &serde_json::json!({"path": path.display().to_string()})
                            )
                            .map_err(|e| (3, e.to_string()))?
                        );
                    } else {
                        println!("{}", path.display());
                    }
                }
            }
            Ok(())
        }
        Commands::Doc {
            topic,
            all,
            llms,
            search,
        } => {
            if let Some(query) = search {
                let hits = doc::search_docs(&query);
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&hits).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    print!("{}", doc::render_search(&query, &hits));
                }
                return Ok(());
            }
            if llms {
                if cli.json {
                    let payload = serde_json::json!({
                        "path": "llms.txt",
                        "content": doc::LLMS_TXT,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    print!("{}", doc::LLMS_TXT);
                }
                return Ok(());
            }
            if all {
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&doc::DOC_PAGES)
                            .map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    print!("{}", doc::render_all());
                }
                return Ok(());
            }
            if let Some(name) = topic {
                if let Some(std_mod) = doc::find_std_module(&name) {
                    if cli.json {
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&std_mod)
                                .map_err(|e| (3, e.to_string()))?
                        );
                    } else {
                        print!("{}", std_mod.content);
                    }
                    return Ok(());
                }
                let Some(page) = doc::find_page(&name) else {
                    let slugs: Vec<&str> = doc::DOC_PAGES.iter().map(|p| p.slug).collect();
                    return Err((
                        2,
                        format!(
                            "unknown doc topic `{name}`. Available topics: {} (or any `std.<module>` name)",
                            slugs.join(", ")
                        ),
                    ));
                };
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(page).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    print!("{}", page.content);
                }
                return Ok(());
            }
            if cli.json {
                let payload = serde_json::json!({
                    "topics": doc::topic_summaries(),
                });
                println!(
                    "{}",
                    serde_json::to_string_pretty(&payload).map_err(|e| (3, e.to_string()))?
                );
            } else {
                print!("{}", doc::render_index());
            }
            Ok(())
        }
    }
}

struct AuditArgs {
    theory: String,
    scope: String,
    witness: Option<PathBuf>,
    fix: Option<PathBuf>,
    class: Option<(PathBuf, String)>,
}

fn emit_static_error(
    json: bool,
    out: Option<&std::path::Path>,
    err: RunnerError,
) -> (i32, String) {
    if !json {
        return (err.exit_code(), err.to_string());
    }
    let report = err.to_static_error_report();
    if let Some(dir) = out
        && let Err(write_err) = write_diagnostics_atomic(dir, &report)
    {
        return (3, write_err.to_string());
    }
    match serde_json::to_string_pretty(&report) {
        Ok(payload) => {
            println!("{payload}");
            (report.exit_code, String::new())
        }
        Err(ser_err) => (3, ser_err.to_string()),
    }
}

fn check_command(
    json: bool,
    target: PathBuf,
    std: Option<PathBuf>,
    out: Option<PathBuf>,
    parent: Option<PathBuf>,
    audit: Option<AuditArgs>,
    cache: bool,
) -> Result<(), (i32, String)> {
    if target.extension().and_then(|s| s.to_str()) != Some("plumb") {
        let err = RunnerError::Validation(format!(
            "`{}` is not a `.plumb` module; Plumb checks `.plumb` files directly.",
            target.display()
        ));
        return Err(emit_static_error(json, out.as_deref(), err));
    }
    let std = std.or_else(default_std_root);
    let std_root = std.as_deref();
    let options = RunOptions {
        class: audit
            .as_ref()
            .and_then(|a| a.class.as_ref())
            .map(|(path, sha)| plumb::runner::ClassPin {
                executable: path,
                sha256: sha,
            }),
        fix: audit.as_ref().and_then(|a| a.fix.as_deref()),
        parent: parent.as_deref(),
        cache,
    };
    let checked = match &audit {
        Some(AuditArgs {
            theory,
            scope,
            witness,
            ..
        }) => run_audit_with_options(
            &target,
            std_root,
            out.as_deref(),
            theory,
            scope,
            witness.as_deref(),
            options,
        ),
        None => run_check_with_options(&target, std_root, out.as_deref(), options),
    }
    .map_err(|e| emit_static_error(json, out.as_deref(), e))?;
    if json {
        let payload = if out.is_some() || parent.is_some() {
            serde_json::to_string_pretty(&checked.receipt)
        } else {
            serde_json::to_string_pretty(&checked.report)
        }
        .map_err(|e| (3, e.to_string()))?;
        println!("{payload}");
    } else {
        for d in &checked.report.diagnostics {
            eprint!("{}", render_diag(d, &checked.sources));
        }
        print!("{}", render_terminal_summary(&checked.receipt.body));
        if let Some(dir) = out {
            println!("\nreceipt written: {}", dir.join("receipt.json").display());
            println!("report written:  {}", dir.join("report.md").display());
        }
    }
    Ok(())
}

fn parity_command(
    json: bool,
    target: PathBuf,
    std: Option<PathBuf>,
    theory: String,
    scope: String,
    points: PathBuf,
    cache: bool,
) -> Result<(), (i32, String)> {
    if target.extension().and_then(|s| s.to_str()) != Some("plumb") {
        return Err((
            2,
            format!(
                "`{}` is not a `.plumb` module; Plumb checks `.plumb` files directly.",
                target.display()
            ),
        ));
    }
    let std = std.or_else(default_std_root);
    let std_root = std.as_deref();
    let report = run_parity_with_cache(&target, std_root, &theory, &scope, &points, cache)
        .map_err(|e| (e.exit_code(), e.to_string()))?;
    if json {
        let payload = serde_json::to_string_pretty(&report).map_err(|e| (3, e.to_string()))?;
        println!("{payload}");
    } else {
        println!(
            "plumb parity  theory={}  scope={}  convention={}",
            report.theory, report.scope, report.log_likelihood_convention
        );
        for pt in &report.points {
            let params = pt
                .parameters
                .iter()
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join(", ");
            println!("\npoint[{}]: {params}", pt.index);
            for (id, block) in &pt.blocks {
                let metric = if let Some(c) = &block.chi2 {
                    let ll = block.log_likelihood.as_deref().unwrap_or("?");
                    format!("chi2={c}  logL={ll}")
                } else if let (Some(lo), Some(hi)) = (&block.chi2_lo, &block.chi2_hi) {
                    let llo = block.log_likelihood_lo.as_deref().unwrap_or("?");
                    let lhi = block.log_likelihood_hi.as_deref().unwrap_or("?");
                    format!("chi2=[{lo}, {hi}]  logL=[{llo}, {lhi}]")
                } else {
                    block.detail.clone().unwrap_or_default()
                };
                println!("  {:<36} {:<16} {metric}", id, block.disposition);
            }
        }
    }
    Ok(())
}
