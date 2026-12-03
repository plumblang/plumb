use clap::{Parser, Subcommand, ValueEnum};
use plumb::evaluate::CheckerRegistry;
use plumb::report::{
    render_compare_verdicts, render_receipt_summary, render_terminal_summary, render_trace,
};
use plumb::runner::{
    BackendPin, BoltzmannPin, CambPin, RunOptions, RunnerError, check_lock_dir, default_std_root,
    doc, load_receipt, lock_dir, run_audit_with_options, run_check_with_options, run_compare,
    run_parity_with_cache, validate_dir_with_cache, write_diagnostics_atomic,
};
use plumb::syntax::diag::{Code, Severity, render as render_diag};
use plumb::syntax::parser::{format as format_module, parse};
use plumb::syntax::span::SourceFile;
use std::fs;
use std::path::PathBuf;
use std::process::ExitCode;

#[derive(Subcommand)]
enum LeanAction {
    /// Print the generated Lean 4 theorem target for a claim.
    Goal {
        /// Path to the `.plumb` module containing the Lean claim.
        target: PathBuf,
        /// Claim name to export (optional when the module has only one Lean claim).
        #[arg(long)]
        claim: Option<String>,
    },
    /// Create a sidecar `.lean` proof file scaffold for a `by lean "..."` claim.
    Init {
        /// Path to the `.plumb` module containing the Lean claim.
        target: PathBuf,
        /// Claim name whose sidecar `.lean` proof file should be created.
        #[arg(long)]
        claim: String,
        /// Overwrite an existing `.lean` file if present.
        #[arg(long)]
        force: bool,
    },
}

#[derive(Parser)]
#[command(
    name = "plumb",
    version,
    about = "Strict referee for empirical and theoretical physics — checks comparisons, systematics, and assumption lineage"
)]
struct Cli {
    /// Emit machine-readable JSON on stdout (including static error reports).
    #[arg(long, global = true)]
    json: bool,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
#[value(rename_all = "snake_case")]
enum DenyStatus {
    /// Deny any finding with disposition `conflict`.
    Conflict,
    /// Deny an audit with status `contradicted`.
    Contradicted,
    /// Deny an audit with status `uncovered`.
    Uncovered,
    /// Deny any finding with disposition `blocked`.
    Blocked,
    /// Deny any finding with disposition `unassessed`.
    Unassessed,
    /// Deny any finding with disposition `out_of_scope`.
    OutOfScope,
    /// Deny any `unresolved` finding or audit status.
    Unresolved,
    /// Deny any `vacuous` audit status or `non_identifiable` finding.
    Vacuous,
    /// Deny any finding with disposition `non_identifiable`.
    NonIdentifiable,
    /// Deny any `systematics_limited` finding or audit status.
    SystematicsLimited,
    /// Deny an audit with status `accommodation`.
    Accommodation,
}

impl DenyStatus {
    fn as_str(self) -> &'static str {
        match self {
            Self::Conflict => "conflict",
            Self::Contradicted => "contradicted",
            Self::Uncovered => "uncovered",
            Self::Blocked => "blocked",
            Self::Unassessed => "unassessed",
            Self::OutOfScope => "out_of_scope",
            Self::Unresolved => "unresolved",
            Self::Vacuous => "vacuous",
            Self::NonIdentifiable => "non_identifiable",
            Self::SystematicsLimited => "systematics_limited",
            Self::Accommodation => "accommodation",
        }
    }

    fn matches(self, report: &plumb::check::Report) -> bool {
        use plumb::domain::AuditStatus;
        let has_finding = |key: &str| {
            report
                .findings
                .values()
                .any(|f| f.disposition.class_key() == key)
        };
        let has_audit = |want: AuditStatus| {
            report.audit_summary.as_ref().is_some_and(|summary| {
                summary.status == want || summary.secondary_statuses.contains(&want)
            })
        };
        match self {
            Self::Conflict => has_finding("conflict"),
            Self::Contradicted => has_audit(AuditStatus::Contradicted),
            Self::Uncovered => has_audit(AuditStatus::Uncovered),
            Self::Blocked => has_finding("blocked"),
            Self::Unassessed => has_finding("unassessed"),
            Self::OutOfScope => has_finding("out_of_scope"),
            Self::Unresolved => has_finding("unresolved") || has_audit(AuditStatus::Unresolved),
            Self::Vacuous => has_audit(AuditStatus::Vacuous),
            Self::NonIdentifiable => has_finding("non_identifiable"),
            Self::SystematicsLimited => {
                has_finding("systematics_limited") || has_audit(AuditStatus::SystematicsLimited)
            }
            Self::Accommodation => has_audit(AuditStatus::Accommodation),
        }
    }
}

#[derive(clap::Args)]
struct CambArgs {
    /// Evaluate explicit bindings with a compatible native CAMB build.
    /// Place HighLExtrapTemplate_lenspotentialCls.dat beside the executable.
    #[arg(long, requires = "camb_sha256", conflicts_with_all = ["class", "witness", "fix"])]
    camb: Option<PathBuf>,
    /// Expected SHA-256 of the reviewed CAMB executable.
    #[arg(long, requires = "camb")]
    camb_sha256: Option<String>,
    /// SHA-256 of an explicitly reviewed replacement high-multipole CAMB template.
    #[arg(long, requires = "camb")]
    camb_template_sha256: Option<String>,
}

#[derive(Subcommand)]
enum Commands {
    #[command(about = "Serve the Plumb Language Server Protocol over stdio")]
    Lsp,
    #[command(about = "Check a .plumb module and optionally write an atomic receipt")]
    Check {
        /// Disable the on-disk evaluation certificate cache for this run.
        #[arg(long)]
        no_cache: bool,
        /// Path to the `.plumb` module to check.
        target: PathBuf,
        /// Directory in which to atomically write `receipt.json` and `report.md` (or `diagnostics.json` on `--json` static error).
        #[arg(long)]
        out: Option<PathBuf>,
        /// Path to a local `std/` standard library directory overriding the embedded stdlib.
        #[arg(long)]
        std: Option<PathBuf>,
        /// Path to a previous `receipt.json` to hash-chain as the predecessor attempt.
        #[arg(long)]
        parent: Option<PathBuf>,
        /// Exit with code 1 if any finding or audit status matches (repeatable).
        #[arg(long, value_enum)]
        deny: Vec<DenyStatus>,
    },
    #[command(about = "Audit a theory against a frozen library scope")]
    Audit {
        /// Evaluate explicit thermodynamics bindings with this CLASS executable.
        #[arg(long, requires = "class_sha256", conflicts_with_all = ["witness", "fix"])]
        class: Option<PathBuf>,
        /// Expected SHA-256 of the reviewed CLASS executable.
        #[arg(long, requires = "class")]
        class_sha256: Option<String>,
        #[command(flatten)]
        camb_args: Box<CambArgs>,
        /// Disable the on-disk evaluation certificate cache for this run.
        #[arg(long)]
        no_cache: bool,
        /// Path to the candidate `.plumb` module containing the audited theory.
        target: PathBuf,
        /// Name of the candidate `theory` to audit.
        #[arg(long)]
        theory: String,
        /// Name of the frozen library `scope` to audit against.
        #[arg(long)]
        scope: String,
        /// JSON map of proposed witness parameter coordinates (`{"param": "value Unit"}`).
        #[arg(long)]
        witness: Option<PathBuf>,
        /// JSON map of coordinates to hold strictly fixed while profiling remaining free parameters without changing theory price.
        #[arg(long)]
        fix: Option<PathBuf>,
        /// Directory in which to atomically write `receipt.json` and `report.md` (or `diagnostics.json` on `--json` static error).
        #[arg(long)]
        out: Option<PathBuf>,
        /// Path to a local `std/` standard library directory overriding the embedded stdlib.
        #[arg(long)]
        std: Option<PathBuf>,
        /// Path to a previous `receipt.json` to hash-chain as the predecessor attempt.
        #[arg(long)]
        parent: Option<PathBuf>,
        /// Exit with code 1 if any finding or audit status matches (repeatable).
        #[arg(long, value_enum)]
        deny: Vec<DenyStatus>,
    },
    #[command(
        about = "Export exact per-block chi2 and log-likelihood at fixed parameter points for external MCMC/fitter parity checks"
    )]
    Parity {
        /// Disable the on-disk evaluation certificate cache for this run.
        #[arg(long)]
        no_cache: bool,
        /// Path to the candidate `.plumb` module containing the theory.
        target: PathBuf,
        /// Name of the `theory` to evaluate.
        #[arg(long)]
        theory: String,
        /// Name of the frozen library `scope` whose blocks to evaluate.
        #[arg(long)]
        scope: String,
        /// JSON file containing a single parameter map or an array of parameter maps.
        #[arg(long)]
        points: PathBuf,
        /// Path to a local `std/` standard library directory overriding the embedded stdlib.
        #[arg(long)]
        std: Option<PathBuf>,
    },
    #[command(about = "Format one or more .plumb modules into canonical layout")]
    Fmt {
        /// Paths to `.plumb` modules to format.
        #[arg(required = true)]
        targets: Vec<PathBuf>,
        /// Check formatting without modifying files; exit with code 2 if any file needs formatting.
        #[arg(long)]
        check: bool,
    },
    #[command(about = "Generate or verify exact-byte SHA-256 lockfile for modules and artifacts")]
    Lock {
        /// Workspace or `std` directory to lock (defaults to the current directory).
        path: Option<PathBuf>,
        /// Verify that the existing lockfile matches on-disk bytes without rewriting it.
        #[arg(long)]
        check: bool,
    },
    #[command(about = "Explain a Plumb diagnostic code (e.g. P0312)")]
    Explain {
        /// Diagnostic code to explain (for example `P0301` or `P0312`).
        code: String,
    },
    #[command(about = "Print the full transitive assumption and bias chain for a receipt")]
    Trace {
        /// Path to a `receipt.json` emitted by `plumb check` or `plumb audit`.
        receipt: PathBuf,
        /// Optional obligation ID to filter the trace to a single finding.
        obligation: Option<String>,
    },
    #[command(
        about = "List built-in verification methods, embedded std modules, or embedded std scopes"
    )]
    List {
        /// Catalog to list (`checkers`, `modules`, or `scopes`).
        #[arg(value_enum)]
        kind: ListKind,
    },
    #[command(about = "Inspect a receipt, verification method, or std module")]
    Show {
        /// Receipt path, built-in checker name, or `std.<module>` path to inspect.
        target: String,
    },
    #[command(
        about = "Validate locked .plumb modules, strict JSON data artifacts, and expectations"
    )]
    Validate {
        /// Disable the on-disk evaluation certificate cache for this run.
        #[arg(long)]
        no_cache: bool,
        /// Directory to validate (defaults to local `std/` and `examples/` when present).
        path: Option<PathBuf>,
    },
    #[command(about = "Run the comparability gate on two receipts")]
    Compare {
        /// Path to the left `receipt.json`.
        left: PathBuf,
        /// Path to the right `receipt.json`.
        right: PathBuf,
    },
    #[command(about = "Inspect a Lean goal or create its proof source")]
    Lean {
        #[command(subcommand)]
        action: LeanAction,
    },
    #[command(about = "Inspect installed verification backends")]
    Doctor {
        /// Include detailed Lean 4 / Lake toolchain and cache diagnostics in plain-text output.
        #[arg(long)]
        lean: bool,
    },
    #[command(about = "Read, search, or export the built-in Plumb user guide")]
    Doc {
        /// Guide topic slug or number (for example `language`, `biases`, or `3`).
        topic: Option<String>,
        /// Print every guide page in order.
        #[arg(long, conflicts_with_all = ["llms", "search", "topic"])]
        all: bool,
        /// Print the compact `llms.txt` reference.
        #[arg(long, conflicts_with_all = ["all", "search", "topic"])]
        llms: bool,
        /// Search all guide pages for a query string.
        #[arg(long, conflicts_with_all = ["all", "llms", "topic"])]
        search: Option<String>,
    },
}

#[derive(Clone, Copy, ValueEnum)]
enum ListKind {
    /// Built-in `by <method>` verification checkers.
    Checkers,
    /// Embedded `std.*` standard-library modules.
    Modules,
    /// Frozen `scope` declarations across embedded `std.*` modules.
    Scopes,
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
        Commands::Lsp => plumb::lsp::run_stdio()
            .map_err(|error| (3, error.to_string()))
            .and_then(|shutdown| shutdown.then_some(()).ok_or((1, String::new()))),
        Commands::Check {
            no_cache,
            target,
            out,
            std,
            parent,
            deny,
        } => check_command(cli.json, target, std, out, parent, None, !no_cache, &deny),
        Commands::Audit {
            class,
            class_sha256,
            camb_args,
            no_cache,
            target,
            theory,
            scope,
            witness,
            fix,
            parent,
            out,
            std,
            deny,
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
                camb: camb_args.camb.zip(camb_args.camb_sha256),
                camb_template_sha256: camb_args.camb_template_sha256,
            }),
            !no_cache,
            &deny,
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
            ListKind::Modules => {
                let modules = doc::list_std_modules();
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&modules).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    for m in modules {
                        println!("{:<48} {}", m.module, m.path);
                    }
                }
                Ok(())
            }
            ListKind::Scopes => {
                let scopes = doc::list_std_scopes();
                if cli.json {
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&scopes).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    for s in scopes {
                        println!(
                            "{:<40} {:<44} checks={}  open={}",
                            s.scope, s.module, s.checks, s.open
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
                    "unknown target `{target}`. Pass a receipt path, a `std.<module>` name, or run `plumb list checkers|modules|scopes`."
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
    camb: Option<(PathBuf, String)>,
    camb_template_sha256: Option<String>,
}

fn emit_static_error(json: bool, out: Option<&std::path::Path>, err: RunnerError) -> (i32, String) {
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

#[allow(clippy::too_many_arguments)]
fn check_command(
    json: bool,
    target: PathBuf,
    std: Option<PathBuf>,
    out: Option<PathBuf>,
    parent: Option<PathBuf>,
    audit: Option<AuditArgs>,
    cache: bool,
    deny: &[DenyStatus],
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
        boltzmann: audit.as_ref().and_then(|a| {
            if let Some((path, sha256)) = &a.camb {
                Some(BoltzmannPin::Camb(CambPin {
                    executable: BackendPin {
                        executable: path,
                        sha256,
                    },
                    template_sha256: a.camb_template_sha256.as_deref(),
                }))
            } else {
                a.class.as_ref().map(|(path, sha256)| {
                    BoltzmannPin::Class(BackendPin {
                        executable: path,
                        sha256,
                    })
                })
            }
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
    let matched: Vec<&str> = deny
        .iter()
        .copied()
        .filter(|status| status.matches(&checked.report))
        .map(DenyStatus::as_str)
        .collect();
    if !matched.is_empty() {
        let msg = if json {
            String::new()
        } else {
            format!("denied status matched: {}", matched.join(", "))
        };
        return Err((1, msg));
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
