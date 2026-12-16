use clap::{Args, Parser, Subcommand, ValueEnum};
use plumb::evaluate::CheckerRegistry;
use plumb::loader::{data_clean, data_fetch, data_path};
use plumb::report::{
    render_axioms, render_goals, render_live_summary, render_receipt_summary, render_trace,
};
use plumb::runner::modules::CheckCache;
use plumb::runner::{
    AuditSelection, BackendPin, BoltzmannPin, CambPin, CheckRun, RunOptions, RunnerError,
    cache_clean, cache_status, default_std_root, doc, load_receipt, lock_dir_with_std,
    run_audit_in, run_check_in, run_parity_with_options, selected_std_parses,
    validate_dir_with_options, write_diagnostics_atomic,
};
use plumb::syntax::diag::{Code, Severity, render as render_diag};
use plumb::syntax::parser::format as format_module;
use plumb::syntax::span::SourceFile;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

mod coverage;
mod discover;
mod forecast;
mod inspect;
mod inspection;
mod library;
mod lineage;
mod receipts;
mod serve;

#[derive(Subcommand)]
enum DataAction {
    /// Download and verify content-addressed standard-library data files into the local cache.
    Fetch {
        /// Fetch every data artifact pinned in the embedded standard library.
        #[arg(long, conflicts_with = "targets")]
        all: bool,
        /// Standard-library module or scope names whose data artifacts to fetch.
        #[arg(value_name = "MODULE", required_unless_present = "all")]
        targets: Vec<String>,
    },
    /// Show the standard-library data cache path, configured mirrors, and cached byte totals.
    Path,
    /// Remove downloaded standard-library data files from the local cache.
    Clean,
}

#[derive(Subcommand)]
enum CacheAction {
    /// Remove cached certificates, scope packs, checked modules, and audit results.
    Clean {
        /// Also remove cached Lean proof verifications and compiled libraries.
        #[arg(long)]
        all: bool,
    },
    /// Show the private cache directory, build ID, and cached entry counts.
    Status,
}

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
    /// Disable network fetches for standard-library data (equivalent to `PLUMB_OFFLINE=1`).
    #[arg(long, global = true)]
    offline: bool,

    #[command(subcommand)]
    command: Commands,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, ValueEnum)]
#[value(rename_all = "snake_case")]
enum DenyStatus {
    /// Deny any finding with disposition `conflict`.
    Conflict,
    /// Deny an empirical conflict on the tested domain, including partial coverage.
    EmpiricalConflict,
    /// Deny an audit without a definitive empirical result.
    Undetermined,
    /// Deny a candidate with unused added parameters.
    UnusedParameters,
    /// Deny any open premise in the assumption ledger.
    OpenPremises,
    /// Deny an audit with status `contradicted`.
    Contradicted,
    /// Deny an audit with status `incomplete`.
    Incomplete,
    /// Deny any finding with disposition `blocked`.
    Blocked,
    /// Deny any finding with disposition `unassessed`.
    Unassessed,
    /// Deny any finding with disposition `out_of_scope`.
    OutOfScope,
    /// Deny any `unresolved` finding or audit status.
    Unresolved,
    /// Deny an audit with status `unaffected`.
    Unaffected,
    /// Deny any finding with disposition `non_identifiable`.
    NonIdentifiable,
    /// Deny any `systematics_limited` finding or audit status.
    SystematicsLimited,
    /// Deny an audit with status `accommodation`.
    Accommodation,
    /// Deny any inconclusive assessment of accommodation against a baseline.
    SurplusInconclusive,
    /// Deny any failed study limit, including limits in linked scopes.
    PolicyRejected,
    /// Deny a study price above its declared maximum.
    PriceExceeded,
    /// Deny a study free-parameter count above its declared maximum.
    FreeParametersExceeded,
}

impl DenyStatus {
    fn as_str(self) -> &'static str {
        match self {
            Self::Conflict => "conflict",
            Self::EmpiricalConflict => "empirical_conflict",
            Self::Undetermined => "undetermined",
            Self::UnusedParameters => "unused_parameters",
            Self::OpenPremises => "open_premises",
            Self::Contradicted => "contradicted",
            Self::Incomplete => "incomplete",
            Self::Blocked => "blocked",
            Self::Unassessed => "unassessed",
            Self::OutOfScope => "out_of_scope",
            Self::Unresolved => "unresolved",
            Self::Unaffected => "unaffected",
            Self::NonIdentifiable => "non_identifiable",
            Self::SystematicsLimited => "systematics_limited",
            Self::Accommodation => "accommodation",
            Self::SurplusInconclusive => "surplus_inconclusive",
            Self::PolicyRejected => "policy_rejected",
            Self::PriceExceeded => "price_exceeded",
            Self::FreeParametersExceeded => "free_parameters_exceeded",
        }
    }

    fn matches(self, report: &plumb::check::Report) -> bool {
        use plumb::domain::{AdmissionStatus, AuditStatus, EmpiricalResult, LimitMetric};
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
        let audit = report.audit_summary.as_ref();
        let admission = audit.map(|s| &s.study_admission);
        let exceeded = |metric| {
            admission.is_some_and(|study| {
                study
                    .limits
                    .iter()
                    .any(|limit| limit.metric == metric && limit.exceeded())
            })
        };
        match self {
            Self::Conflict => has_finding("conflict"),
            Self::EmpiricalConflict => {
                audit.is_some_and(|s| s.empirical == EmpiricalResult::Conflict)
            }
            Self::Undetermined => {
                audit.is_some_and(|s| s.empirical == EmpiricalResult::Undetermined)
            }
            Self::UnusedParameters => audit.is_some_and(|s| !s.unused_parameters.is_empty()),
            Self::OpenPremises => report.axiom_summary.counts.open_premises != 0,
            Self::Contradicted => has_audit(AuditStatus::Contradicted),
            Self::Incomplete => has_audit(AuditStatus::Incomplete),
            Self::Blocked => has_finding("blocked"),
            Self::Unassessed => has_finding("unassessed"),
            Self::OutOfScope => has_finding("out_of_scope"),
            Self::Unresolved => has_finding("unresolved") || has_audit(AuditStatus::Unresolved),
            Self::Unaffected => has_audit(AuditStatus::Unaffected),
            Self::NonIdentifiable => has_finding("non_identifiable"),
            Self::SystematicsLimited => {
                has_finding("systematics_limited") || has_audit(AuditStatus::SystematicsLimited)
            }
            Self::Accommodation => has_audit(AuditStatus::Accommodation),
            Self::SurplusInconclusive => audit.is_some_and(|s| s.predictive_surplus.inconclusive()),
            Self::PolicyRejected => {
                admission.is_some_and(|a| a.status == AdmissionStatus::Rejected)
            }
            Self::PriceExceeded => exceeded(LimitMetric::Price),
            Self::FreeParametersExceeded => exceeded(LimitMetric::FreeParameters),
        }
    }
}

#[derive(clap::Args)]
struct CambArgs {
    /// Evaluate explicit bindings with a compatible native CAMB build.
    /// Place HighLExtrapTemplate_lenspotentialCls.dat beside the executable.
    #[arg(long, conflicts_with_all = ["class", "witness", "fix"])]
    camb: Option<PathBuf>,
    /// Expected SHA-256 of the reviewed CAMB executable.
    #[arg(long, requires = "camb")]
    camb_sha256: Option<String>,
    /// SHA-256 of an explicitly reviewed replacement high-multipole CAMB template.
    #[arg(long, requires = "camb")]
    camb_template_sha256: Option<String>,
}

#[derive(Args)]
struct CheckOptions {
    /// Disable the private evaluation cache for this run.
    #[arg(long)]
    no_cache: bool,
    /// Require all workspace inputs to match plumb.lock.
    #[arg(long)]
    locked: bool,
    /// Directory in which to write the receipt and report.
    #[arg(long)]
    out: Option<PathBuf>,
    /// Overwrite the previous receipt and report in --out.
    #[arg(long, requires = "out")]
    force: bool,
    /// Path to a local standard library overriding embedded std.
    #[arg(long)]
    std: Option<PathBuf>,
    /// Path to a previous receipt to record as the predecessor.
    #[arg(long)]
    parent: Option<PathBuf>,
    /// Exit with code 1 if a finding, scientific status or study limit matches (repeatable).
    #[arg(long, value_enum)]
    deny: Vec<DenyStatus>,
}

#[derive(Subcommand)]
enum Commands {
    #[command(about = "Serve the Plumb Language Server Protocol over stdio")]
    Lsp,
    #[command(
        about = "Answer verification and inspection requests as JSON lines over stdio, keeping checked modules warm"
    )]
    Serve {
        #[arg(long, hide = true)]
        worker: bool,
    },
    #[command(about = "Check a .plumb module and optionally write an atomic receipt")]
    Check {
        /// Path to the .plumb module to check.
        target: PathBuf,
        #[command(flatten)]
        options: CheckOptions,
    },
    #[command(about = "List named audits, their coordinates and evidence without running them")]
    Experiments {
        /// Path to a candidate .plumb module.
        target: PathBuf,
    },
    /// Show resolved theories, quantities, premises and their dependency graph.
    Expand(inspect::Expand),
    /// Trace possible consequences of editing a symbol through reverse dependencies.
    Impact(inspect::Impact),
    /// Find observations and missing inputs across libraries without evaluating measurements.
    Discover(discover::Args),
    /// Audit selected theories on the same inputs and trace observations back to their blocks.
    Coverage(coverage::Args),
    /// Check the power and data lineage of a prospective study.
    Forecast(forecast::Args),
    #[command(about = "Audit a theory against a frozen library scope")]
    Audit {
        /// Path to the candidate .plumb module.
        target: PathBuf,
        /// Run the named audit declared in the file.
        #[arg(long, conflicts_with_all = ["theory", "scope", "witness", "fix", "class", "camb"])]
        case: Option<String>,
        /// Name of the candidate theory (defaults to the only theory in the file).
        #[arg(long)]
        theory: Option<String>,
        /// Name of the referee scope (defaults to the scope in the file's audit declaration).
        #[arg(long)]
        scope: Option<String>,
        /// Evaluate explicit thermodynamics bindings with this CLASS executable.
        #[arg(long, conflicts_with_all = ["witness", "fix"])]
        class: Option<PathBuf>,
        /// Verify the CLASS executable against this SHA-256 digest.
        #[arg(long, requires = "class")]
        class_sha256: Option<String>,
        #[command(flatten)]
        camb_args: Box<CambArgs>,
        /// JSON map of proposed witness coordinates (`{"param": "value Unit"}`).
        #[arg(long)]
        witness: Option<PathBuf>,
        /// JSON map of coordinates to hold fixed while profiling remaining free parameters.
        #[arg(long)]
        fix: Option<PathBuf>,
        #[command(flatten)]
        options: CheckOptions,
    },
    /// Inspect a frozen scope's requirements or see what a candidate still owes.
    Requirements {
        /// A .plumb file. Omit with --scope to inspect the referee before writing a candidate.
        target: Option<PathBuf>,
        /// Print an unfilled candidate source for a locked scalar scope.
        #[arg(long, requires = "scope", conflicts_with_all = ["target", "case", "theory", "json"])]
        template: bool,
        #[command(flatten)]
        inspection: Inspection,
    },
    /// Explain one exact finding, its evidence, prerequisites and next check.
    Why {
        /// A receipt.json to inspect directly or a .plumb file to check now.
        target: PathBuf,
        /// Exact finding ID, including any scope prefix (e.g. std.gravity.cassini::cassini).
        #[arg(long)]
        obligation: String,
        #[command(flatten)]
        inspection: Inspection,
    },
    #[command(about = "List what a module or audit still needs: its typed open goals")]
    Goals {
        /// Path to the .plumb module.
        target: PathBuf,
        /// Run the named audit declared in the file.
        #[arg(long, conflicts_with_all = ["theory", "scope"])]
        case: Option<String>,
        /// Audit this candidate theory (defaults to the only theory in the file).
        #[arg(long)]
        theory: Option<String>,
        /// Audit against this referee scope (defaults to the scope in the file's audit declaration).
        #[arg(long)]
        scope: Option<String>,
        /// Path to a local standard library overriding embedded std.
        #[arg(long)]
        std: Option<PathBuf>,
        /// Require all workspace inputs to match plumb.lock.
        #[arg(long)]
        locked: bool,
        /// Disable the private evaluation cache for this run.
        #[arg(long)]
        no_cache: bool,
    },
    #[command(about = "Create a starter .plumb project")]
    Init {
        /// Directory to create the files in (defaults to the current directory).
        #[arg(default_value = ".")]
        dir: PathBuf,
        /// Choose arithmetic, data, an audit, a laboratory experiment or a Lean proof.
        #[arg(long, value_enum, default_value = "basic")]
        template: Template,
        /// Overwrite existing starter files.
        #[arg(long)]
        force: bool,
    },
    #[command(
        about = "Export exact per-block chi2 and log-likelihood at fixed parameter points for external MCMC/fitter parity checks"
    )]
    Parity {
        /// Require all workspace inputs to match plumb.lock.
        #[arg(long)]
        locked: bool,
        /// Disable the private evaluation cache for this run.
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
        /// Read unit symbols from this locked standard library when parsing workspace files.
        #[arg(long)]
        std: Option<PathBuf>,
    },
    #[command(about = "Pack, vendor or inspect independent scientific libraries offline")]
    Library {
        #[command(subcommand)]
        action: library::Action,
    },
    #[command(about = "Generate or verify exact-byte SHA-256 lockfile for modules and artifacts")]
    Lock {
        /// Workspace or `std` directory to lock (defaults to the current directory).
        path: Option<PathBuf>,
        /// Verify that the existing lockfile matches on-disk bytes without rewriting it.
        #[arg(long)]
        check: bool,
        /// Read unit symbols from this locked standard library when parsing workspace files.
        #[arg(long)]
        std: Option<PathBuf>,
        /// Admit reviewed library changes and local referees that depend on them.
        #[arg(long, conflicts_with = "check")]
        review_libraries: bool,
    },
    #[command(about = "Explain a Plumb diagnostic code (e.g. P0312)")]
    Explain {
        /// Diagnostic code to explain (for example `P0301` or `P0312`).
        code: String,
    },
    #[command(
        about = "Group the assumptions a module, obligation or audit rests on into discharged, postulates, empirical floor, open premises and tested domain"
    )]
    Axioms {
        /// Path to the .plumb module.
        target: PathBuf,
        /// Run the named audit declared in the file.
        #[arg(long, conflicts_with_all = ["theory", "scope"])]
        case: Option<String>,
        /// Audit this theory (defaults to the only theory in the file).
        #[arg(long)]
        theory: Option<String>,
        /// Audit against this scope (defaults to the scope in the file's audit declaration).
        #[arg(long)]
        scope: Option<String>,
        /// Only the assumptions reached by this claim, comparison or scope check.
        #[arg(long)]
        obligation: Option<String>,
        /// Path to a local standard library overriding embedded std.
        #[arg(long)]
        std: Option<PathBuf>,
        /// Require all workspace inputs to match plumb.lock.
        #[arg(long)]
        locked: bool,
        /// Disable the private evaluation cache for this run.
        #[arg(long)]
        no_cache: bool,
    },
    /// Compare certified conflict cores with a published fit and a control audit.
    Lineage(lineage::Args),
    #[command(about = "Print the full transitive assumption and bias chain for a receipt")]
    Trace {
        /// Path to a `receipt.json` emitted by `plumb check` or `plumb audit`.
        receipt: PathBuf,
        /// Only the finding of this claim, comparison or scope check.
        #[arg(long)]
        obligation: Option<String>,
    },
    #[command(about = "List checkers, modules, scopes, units, or roles")]
    List {
        /// Catalog to list.
        #[arg(value_enum)]
        kind: ListKind,
        /// Show entries matching this substring (case-insensitive).
        #[arg(long)]
        filter: Option<String>,
    },
    #[command(about = "Inspect a receipt, verification method, std module, or std scope")]
    Show {
        /// Receipt path, checker name, module name, or scope name.
        target: String,
    },
    #[command(
        about = "Validate locked .plumb modules, strict JSON data artifacts, and expectations"
    )]
    Validate {
        /// Disable the private evaluation cache for this run.
        #[arg(long)]
        no_cache: bool,
        /// Directory to validate (defaults to local `std/` and `examples/` when present).
        path: Option<PathBuf>,
    },
    #[command(about = "Run the comparability gate on two receipts")]
    Compare(receipts::Compare),
    /// Show scientific and provenance changes between receipts. Use compare for comparability.
    Diff(receipts::Diff),
    /// Recheck a locked receipt offline without cached results or external tools.
    Replay(receipts::Replay),
    #[command(about = "Inspect a Lean goal or create its proof source")]
    Lean {
        #[command(subcommand)]
        action: LeanAction,
    },
    #[command(about = "Inspect or clear the private evaluation cache")]
    Cache {
        #[command(subcommand)]
        action: CacheAction,
    },
    #[command(about = "Fetch, locate, or clear cached standard-library data files")]
    Data {
        #[command(subcommand)]
        action: DataAction,
    },
    #[command(about = "Inspect installed verification backends")]
    Doctor {
        /// Include detailed Lean 4 / Lake toolchain and cache diagnostics in plain-text output.
        #[arg(long)]
        lean: bool,
    },
    #[command(about = "Read, search, or export the built-in Plumb user guide")]
    Doc {
        /// Guide topic slug or number, `units`, or a `std.<module>` name (for example `language`, `units`, or `std.core`).
        topic: Option<String>,
        /// Print every guide page in order.
        #[arg(long, conflicts_with_all = ["llms", "search", "topic"])]
        all: bool,
        /// Print the compact `llms.txt` reference.
        #[arg(long, conflicts_with_all = ["all", "search", "topic"])]
        llms: bool,
        /// Print SKILL.md for general work or for proposing a theory to a locked study.
        #[arg(long, value_enum, num_args = 0..=1, default_missing_value = "general",
            conflicts_with_all = ["all", "llms", "search", "topic"])]
        skill: Option<AgentSkill>,
        /// Search all guide pages for a query string.
        #[arg(long, conflicts_with_all = ["all", "llms", "topic"])]
        search: Option<String>,
    },
}

#[derive(Clone, Copy, ValueEnum)]
enum AgentSkill {
    General,
    Study,
}

#[derive(Clone, Copy, ValueEnum)]
enum ListKind {
    /// Built-in `by <method>` verification checkers.
    Checkers,
    /// Embedded `std.*` standard-library modules.
    Modules,
    /// Frozen `scope` declarations across embedded `std.*` modules.
    Scopes,
    /// Built-in units grouped by dimension.
    Units,
    /// Observable roles declared in embedded std.
    Roles,
}

#[derive(Clone, Copy, ValueEnum)]
enum Template {
    Basic,
    Data,
    Audit,
    Laboratory,
    Lean,
}

/// Why a command failed: its exit code and what `main` prints on stderr.
enum CliError {
    /// A problem printed after `error: `.
    Message(i32, String),
    /// Text already rendered for the terminal, such as compiler diagnostics, printed as is; empty
    /// when the command reported the failure on stdout.
    Rendered(i32, String),
}

impl From<(i32, String)> for CliError {
    fn from((code, message): (i32, String)) -> Self {
        Self::Message(code, message)
    }
}

fn main() -> ExitCode {
    let cli = Cli::parse();
    match dispatch(cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(CliError::Message(code, message)) => {
            eprintln!("error: {message}");
            ExitCode::from(code as u8)
        }
        Err(CliError::Rendered(code, text)) => {
            eprint!("{text}");
            ExitCode::from(code as u8)
        }
    }
}

fn dispatch(cli: Cli) -> Result<(), CliError> {
    // An installer can replace the executable path while a check is running.
    let writing_evidence = match &cli.command {
        Commands::Check { options, .. } | Commands::Audit { options, .. } => options.out.is_some(),
        Commands::Forecast(args) => args.out.is_some(),
        Commands::Serve { worker: true } | Commands::Replay(_) => true,
        _ => false,
    };
    if writing_evidence {
        plumb::evidence::compiler_sha256().map_err(|e| (3, e.to_string()))?;
    }
    match cli.command {
        Commands::Lsp => plumb::lsp::run_stdio()
            .map_err(|error| CliError::Message(3, error.to_string()))
            .and_then(|shutdown| {
                shutdown
                    .then_some(())
                    .ok_or(CliError::Rendered(1, String::new()))
            }),
        Commands::Serve { worker } => serve::run(worker, cli.offline),
        Commands::Forecast(args) => forecast::command(
            args,
            cli.json,
            cli.offline,
            &mut Out::Stdout,
            &mut CheckCache::default(),
        ),
        Commands::Coverage(args) => coverage::command(
            args,
            cli.json,
            cli.offline,
            &mut Out::Stdout,
            &mut CheckCache::default(),
        ),
        Commands::Discover(args) => discover::command(args, cli.json, &mut Out::Stdout),
        Commands::Expand(args) => inspect::command(
            args.into(),
            cli.json,
            cli.offline,
            &mut Out::Stdout,
            &mut CheckCache::default(),
        ),
        Commands::Impact(args) => inspect::command(
            args.into(),
            cli.json,
            cli.offline,
            &mut Out::Stdout,
            &mut CheckCache::default(),
        ),
        Commands::Check { target, options } => check_command(
            cli.json,
            cli.offline,
            target,
            options,
            None,
            &mut Out::Stdout,
            &mut CheckCache::default(),
        ),
        Commands::Experiments { target } => {
            let plans = require_plumb_file(&target)
                .and_then(|_| plumb::runner::experiments(&target))
                .map_err(|error| {
                    emit_static_error(cli.json, None, error, None, false, &mut Out::Stdout)
                })?;
            if cli.json {
                return print_json(&plans);
            }
            for plan in plans {
                println!("{}  {} against {}", plan.name, plan.theory, plan.scope);
                for (id, value) in plan.fixed {
                    println!("  fix {id} = {value}");
                }
                for id in plan.free {
                    println!("  free {id}");
                }
                if let Some(path) = plan.witness {
                    println!(
                        "  witness from {path}  sha256 {}",
                        plan.witness_sha256.unwrap_or_default()
                    );
                }
                if let Some(id) = plan.published_fit {
                    println!("  published fit {id}");
                }
            }
            Ok(())
        }
        Commands::Audit {
            case,
            class,
            class_sha256,
            camb_args,
            target,
            theory,
            scope,
            witness,
            fix,
            options,
        } => {
            let CambArgs {
                camb,
                camb_sha256,
                camb_template_sha256,
            } = *camb_args;
            check_command(
                cli.json,
                cli.offline,
                target,
                options,
                Some(AuditArgs {
                    case,
                    theory,
                    scope,
                    witness,
                    fix,
                    class: class.map(|path| (path, class_sha256)),
                    camb: camb.map(|path| (path, camb_sha256)),
                    camb_template_sha256,
                }),
                &mut Out::Stdout,
                &mut CheckCache::default(),
            )
        }
        Commands::Requirements {
            target,
            template,
            mut inspection,
        } => {
            inspection.offline = cli.offline;
            inspection::requirements(
                cli.json,
                target,
                template,
                inspection,
                &mut Out::Stdout,
                &mut CheckCache::default(),
            )
        }
        Commands::Why {
            target,
            obligation,
            mut inspection,
        } => {
            inspection.offline = cli.offline;
            inspection::why(
                cli.json,
                target,
                &obligation,
                inspection,
                &mut Out::Stdout,
                &mut CheckCache::default(),
            )
        }
        Commands::Goals {
            case,
            target,
            theory,
            scope,
            std,
            locked,
            no_cache,
        } => goals_command(
            cli.json,
            target,
            Inspection {
                case,
                theory,
                scope,
                std,
                locked,
                no_cache,
                offline: cli.offline,
            },
            &mut Out::Stdout,
            &mut CheckCache::default(),
        ),
        Commands::Init {
            dir,
            template,
            force,
        } => init_command(cli.json, &dir, template, force),
        Commands::Parity {
            no_cache,
            locked,
            target,
            theory,
            scope,
            points,
            std,
        } => parity_command(
            cli.json,
            target,
            std,
            theory,
            scope,
            points,
            !no_cache,
            locked,
            cli.offline,
        ),
        Commands::Fmt {
            targets,
            check: check_only,
            std,
        } => {
            let parses =
                selected_std_parses(std.as_deref()).map_err(|e| (e.exit_code(), e.to_string()))?;
            let mut statuses = Vec::new();
            let mut needs_format = false;
            for target in &targets {
                let text = fs::read_to_string(target)
                    .map_err(|e| (2, format!("cannot read `{}`: {e}", target.display())))?;
                let file = SourceFile::new(target.display().to_string(), text.clone());
                let parsed = parses.symbols().parse(&file);
                if parsed
                    .diagnostics
                    .iter()
                    .any(|d| d.severity == Severity::Error)
                {
                    let rendered = parsed
                        .diagnostics
                        .iter()
                        .map(|d| render_diag(d, std::slice::from_ref(&file)))
                        .collect();
                    return Err(CliError::Rendered(2, rendered));
                }
                let formatted = format_module(&parsed.module, &file);
                let changed = formatted != text;
                if check_only && changed {
                    if !cli.json {
                        return Err(CliError::Message(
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
                return Err(CliError::Rendered(2, String::new()));
            }
            Ok(())
        }
        Commands::Library { action } => library::run(cli.json, action),
        Commands::Lock {
            path,
            check,
            std,
            review_libraries,
        } => {
            let root = path.unwrap_or_else(|| PathBuf::from("."));
            let (lock_path, lock) = if review_libraries {
                selected_std_parses(std.as_deref()).and_then(|parses| {
                    plumb::loader::library::lock_reviewed_with_parses(&root, parses)
                        .map_err(RunnerError::from)
                })
            } else {
                lock_dir_with_std(&root, std.as_deref(), check)
            }
            .map_err(|e| (e.exit_code(), lock_error_message(&e, &root)))?;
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
                return Err(CliError::Message(
                    2,
                    unknown_diagnostic_message(&code, &norm),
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
        Commands::Axioms {
            case,
            target,
            theory,
            scope,
            obligation,
            std,
            locked,
            no_cache,
        } => axioms_command(
            cli.json,
            target,
            Inspection {
                case,
                theory,
                scope,
                std,
                locked,
                no_cache,
                offline: cli.offline,
            },
            obligation,
            &mut Out::Stdout,
            &mut CheckCache::default(),
        ),
        Commands::Lineage(args) => lineage::run(args, cli.json),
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
                    let mut trace =
                        serde_json::to_value(&f.assumptions).map_err(|e| (3, e.to_string()))?;
                    if let Some(checker) = &f.checker_id {
                        trace["checker_id"] = checker.as_str().into();
                    }
                    map.insert(oid.clone(), trace);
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
        Commands::List { kind, filter } => list_command(cli.json, kind, filter.as_deref()),
        Commands::Show { target } => show_command(cli.json, &target, &mut Out::Stdout),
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
                    validate_dir_with_options(&root, !no_cache, cli.offline)
                        .map_err(|e| (e.exit_code(), lock_error_message(&e, &root)))?,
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
        Commands::Diff(args) => receipts::diff(cli.json, args, &mut Out::Stdout),
        Commands::Replay(args) => receipts::replay(cli.json, args, &mut Out::Stdout),
        Commands::Compare(args) => receipts::compare(cli.json, args, &mut Out::Stdout),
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
                    for key in ["lean", "lake"] {
                        println!("{key}: {}", b[key].as_str().unwrap_or("unavailable"));
                    }
                    let sandbox = ["bwrap", "namespace", "sandbox_exec"]
                        .into_iter()
                        .find_map(|key| b[key].as_str());
                    println!(
                        "sandbox: {}",
                        sandbox.unwrap_or("none (only allowlisted closed tactics run)")
                    );
                    println!("mode: {}", b["mode"].as_str().unwrap_or("unavailable"));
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
        Commands::Cache { action } => {
            let cwd = std::env::current_dir().map_err(|e| (2, e.to_string()))?;
            match action {
                CacheAction::Status => {
                    let status = cache_status(&cwd).map_err(|e| (e.exit_code(), e.to_string()))?;
                    if cli.json {
                        print_json(&status)?;
                    } else {
                        println!("cache dir: {}", status.cache_dir);
                        println!("build id:  {}", status.build_id);
                        println!(
                            "entries:   {} ({} bytes)",
                            status.total_entries, status.total_bytes
                        );
                        for bucket in &status.buckets {
                            println!(
                                "  {:<14} {} ({} bytes)",
                                format!("{}:", bucket.name),
                                bucket.entries,
                                bucket.bytes
                            );
                        }
                    }
                }
                CacheAction::Clean { all } => {
                    let report =
                        cache_clean(&cwd, all).map_err(|e| (e.exit_code(), e.to_string()))?;
                    if cli.json {
                        print_json(&report)?;
                    } else if report.buckets_cleaned.is_empty() {
                        println!(
                            "plumb cache clean ok  dir={}  nothing to remove",
                            report.cache_dir
                        );
                    } else {
                        println!(
                            "plumb cache clean ok  dir={}  removed_entries={}  removed_bytes={}  buckets={}",
                            report.cache_dir,
                            report.removed_entries,
                            report.removed_bytes,
                            report.buckets_cleaned.join(",")
                        );
                    }
                }
            }
            Ok(())
        }
        Commands::Data { action } => {
            match action {
                DataAction::Fetch { all, targets } => {
                    let report = data_fetch(all, &targets, cli.offline, !cli.json)
                        .map_err(|e| (e.exit_code(), e.to_string()))?;
                    if cli.json {
                        print_json(&report)?;
                    } else {
                        println!(
                            "plumb data fetch ok  dir={}  requested={}  cached={}  fetched={} ({} bytes)",
                            report.data_dir,
                            report.requested,
                            report.already_cached,
                            report.fetched,
                            report.fetched_bytes
                        );
                    }
                }
                DataAction::Path => {
                    let report =
                        data_path(cli.offline).map_err(|e| (e.exit_code(), e.to_string()))?;
                    if cli.json {
                        print_json(&report)?;
                    } else {
                        println!("{}", report.data_dir);
                    }
                }
                DataAction::Clean => {
                    let report = data_clean().map_err(|e| (e.exit_code(), e.to_string()))?;
                    if cli.json {
                        print_json(&report)?;
                    } else if report.removed_entries == 0 {
                        println!(
                            "plumb data clean ok  dir={}  nothing to remove",
                            report.data_dir
                        );
                    } else {
                        println!(
                            "plumb data clean ok  dir={}  removed_entries={}  removed_bytes={}",
                            report.data_dir, report.removed_entries, report.removed_bytes
                        );
                    }
                }
            }
            Ok(())
        }
        Commands::Doc {
            topic,
            all,
            llms,
            skill,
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
            if llms || skill.is_some() {
                let (path, content) = match skill {
                    Some(AgentSkill::General) => ("SKILL.md", doc::AGENT_SKILL),
                    Some(AgentSkill::Study) => ("SKILL.md", doc::STUDY_SKILL),
                    None => ("llms.txt", doc::LLMS_TXT),
                };
                if cli.json {
                    let payload = serde_json::json!({
                        "path": path,
                        "content": content,
                    });
                    println!(
                        "{}",
                        serde_json::to_string_pretty(&payload).map_err(|e| (3, e.to_string()))?
                    );
                } else {
                    print!("{content}");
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
                if doc::is_units_topic(&name) {
                    if cli.json {
                        let payload = serde_json::json!({
                            "topic": "units",
                            "units": doc::list_units(""),
                        });
                        println!(
                            "{}",
                            serde_json::to_string_pretty(&payload)
                                .map_err(|e| (3, e.to_string()))?
                        );
                    } else {
                        print!("{}", doc::render_units_doc());
                    }
                    return Ok(());
                }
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
                    let scopes = doc::list_std_scopes();
                    if let Some(scope) = scopes.iter().find(|scope| {
                        scope.scope.eq_ignore_ascii_case(&name)
                            || scope.short_name().eq_ignore_ascii_case(&name)
                            || scope.qualified_name().eq_ignore_ascii_case(&name)
                    }) {
                        return Err(CliError::Message(
                            2,
                            format!(
                                "scope `{}`\nhelp: try `plumb show {}`.",
                                scope.scope, scope.scope
                            ),
                        ));
                    }
                    let modules = doc::list_std_modules();
                    let hint = doc::discovery_suggestion(
                        &name,
                        doc::DOC_PAGES
                            .iter()
                            .map(|p| p.slug)
                            .chain(
                                doc::DOC_PAGES
                                    .iter()
                                    .flat_map(|p| p.aliases.iter().copied()),
                            )
                            .chain(std::iter::once("units"))
                            .chain(modules.iter().map(|m| m.module))
                            .chain(scopes.iter().map(|scope| scope.scope.as_str())),
                    );
                    return Err(CliError::Message(
                        2,
                        format!(
                            "unknown doc topic `{name}`.{hint} Run `plumb doc` to see available topics."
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

fn unknown_diagnostic_message(code: &str, norm: &str) -> String {
    let path = Path::new(code);
    let receipt_path = if path.is_dir() {
        Some(path.join("receipt.json"))
    } else if path
        .extension()
        .is_some_and(|extension| extension == "json")
    {
        Some(path.to_path_buf())
    } else {
        None
    };
    let codes: Vec<_> = Code::ALL.iter().map(|code| code.as_str()).collect();
    let matches = plumb::domain::names::closest_names(norm, codes.iter().map(String::as_str), 1);
    let hint = if receipt_path.is_none() && !matches.is_empty() {
        format!(
            "\nhelp: did you mean {}?",
            matches
                .iter()
                .map(|code| format!("`{code}`"))
                .collect::<Vec<_>>()
                .join(" or ")
        )
    } else {
        String::new()
    };
    let inspection = if let Some(path) = receipt_path {
        let path = shell_path(&path);
        format!(
            "Inspect the receipt with `plumb show {path}`, or inspect one finding with `plumb why {path} --obligation <id>`."
        )
    } else {
        "Inspect a saved receipt with `plumb show <receipt.json>`, or inspect one finding with `plumb why <receipt.json> --obligation <id>`. For a run directory, use its `receipt.json`.".to_owned()
    };
    format!(
        "unknown diagnostic code `{code}`. `plumb explain` takes a diagnostic code such as `P0312`.{hint}\nhelp: {inspection}"
    )
}

fn show_command(json: bool, target: &str, out: &mut Out) -> Result<(), CliError> {
    let as_path = PathBuf::from(target);
    if as_path.exists() && as_path.is_file() {
        let receipt = load_receipt(&as_path).map_err(|e| (e.exit_code(), e.to_string()))?;
        if json {
            out.json(&receipt)?;
        } else {
            print!("{}", render_receipt_summary(&receipt));
        }
        return Ok(());
    }

    let checkers = CheckerRegistry::builtin();
    if let Some(c) = checkers.get(target) {
        if json {
            out.json(c)?;
        } else {
            println!("{} [{:?}] {}", c.id, c.evidence_method, c.summary);
        }
        return Ok(());
    }

    let scopes = doc::list_std_scopes();
    let scope = scopes
        .iter()
        .find(|scope| scope.scope == target || scope.qualified_name() == target);
    let short_matches: Vec<_> = scopes
        .iter()
        .filter(|scope| scope.short_name() == target)
        .collect();
    if let Some(scope) = scope.or(match short_matches.as_slice() {
        [only] => Some(*only),
        _ => None,
    }) {
        let details = doc::show_std_scope(scope).map_err(|e| (e.exit_code(), e.to_string()))?;
        if json {
            out.json(&details)?;
        } else {
            println!("{} ({})", details.scope, details.module);
            println!("Checks");
            for check in &details.checks {
                let observations = check.observations.join(", ");
                let after = check.after.join(", ");
                print!("  {}", check.name);
                if !observations.is_empty() {
                    print!(" — {observations}");
                }
                for condition in &check.accept {
                    print!(" | accept {condition}");
                }
                if !after.is_empty() {
                    print!(" (after {after})");
                }
                println!();
            }
            if !details.open.is_empty() {
                println!("Open items");
                for item in &details.open {
                    println!("  {} — {}", item.name, item.phenomenon);
                }
            }
            println!("Required roles");
            for role in &details.required_roles {
                println!("  {role}");
            }
        }
        return Ok(());
    }
    if !short_matches.is_empty() {
        let names = short_matches
            .iter()
            .map(|scope| scope.scope.as_str())
            .collect::<Vec<_>>();
        return Err(CliError::Message(
            2,
            format!(
                "scope `{target}` is ambiguous. Choose one of {}.",
                names.join(", ")
            ),
        ));
    }

    if let Some(std_mod) = doc::find_std_module(target) {
        if json {
            out.json(&std_mod)?;
        } else {
            print!("{}", std_mod.content);
        }
        return Ok(());
    }

    let modules = doc::list_std_modules();
    let candidates = checkers.list();
    let hint = doc::discovery_suggestion(
        target,
        modules
            .iter()
            .map(|m| m.module)
            .chain(scopes.iter().map(|s| s.scope.as_str()))
            .chain(scopes.iter().map(doc::StdScopeEntry::short_name))
            .chain(candidates.iter().map(|c| c.id.as_str())),
    );
    Err(CliError::Message(
        2,
        format!(
            "unknown target `{target}`.{hint} Run `plumb list modules`, `plumb list scopes`, or `plumb list checkers`."
        ),
    ))
}

/// Where a command's `--json` payload goes: stdout for the CLI, or one captured value for
/// `plumb serve`, which frames it as a compact JSON line.
enum Out {
    Stdout,
    Capture(Option<Box<serde_json::value::RawValue>>),
}

impl Out {
    fn json(&mut self, value: &impl serde::Serialize) -> Result<(), CliError> {
        match self {
            Out::Stdout => print_json(value),
            Out::Capture(slot) => {
                *slot =
                    Some(serde_json::value::to_raw_value(value).map_err(|e| (3, e.to_string()))?);
                Ok(())
            }
        }
    }
}

fn print_json(value: &impl serde::Serialize) -> Result<(), CliError> {
    println!(
        "{}",
        serde_json::to_string_pretty(value).map_err(|e| (3, e.to_string()))?
    );
    Ok(())
}

fn list_command(json: bool, kind: ListKind, filter: Option<&str>) -> Result<(), CliError> {
    let filter = filter.unwrap_or_default().to_lowercase();
    let matches = |fields: &[&str]| doc::contains_filter(&filter, fields);
    match kind {
        ListKind::Checkers => {
            let registry = CheckerRegistry::builtin();
            let mut checkers = registry.list();
            checkers.retain(|c| matches(&[&c.id, &c.summary]));
            if json {
                return print_json(&checkers);
            }
            for c in checkers {
                println!("{:<28} [{:?}] {}", c.id, c.evidence_method, c.summary);
            }
        }
        ListKind::Modules => {
            let mut modules = doc::list_std_modules();
            modules.retain(|m| matches(&[m.module, m.path]));
            if json {
                return print_json(&modules);
            }
            for m in modules {
                println!("{:<48} {}", m.module, m.path);
            }
        }
        ListKind::Scopes => {
            let mut scopes = doc::list_std_scopes();
            scopes.retain(|s| matches(&[&s.scope, s.module]));
            if json {
                return print_json(&scopes);
            }
            for s in scopes {
                println!(
                    "{:<40} {:<44} checks={}  open={}",
                    s.scope, s.module, s.checks, s.open
                );
            }
        }
        ListKind::Units => {
            let units = doc::list_units(&filter);
            if json {
                return print_json(&units);
            }
            print!("{}", doc::render_units(&units));
        }
        ListKind::Roles => {
            let mut roles = doc::list_std_roles();
            roles.retain(|r| matches(&[&r.role, &r.coordinates, &r.unit, r.module]));
            if json {
                return print_json(&roles);
            }
            for r in roles {
                println!(
                    "{:<45} {:<18} {}",
                    r.role + &r.coordinates,
                    r.unit,
                    r.module
                );
            }
        }
    }
    Ok(())
}

fn shell_path(path: &Path) -> String {
    let path = path.to_string_lossy();
    if path.starts_with('-') {
        return shell_path(&Path::new(".").join(path.as_ref()));
    }
    if path
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || b"._/-".contains(&b))
    {
        path.into_owned()
    } else {
        format!("'{}'", path.replace('\'', "'\\''"))
    }
}

fn init_command(json: bool, dir: &Path, template: Template, force: bool) -> Result<(), CliError> {
    const BASIC: &str = "claim distance_conversion: 1 km == 1000 m
  expect conditional_result
  by exact_rational
";
    const DATA: &str = r#"
role demo.length: m

artifact samples: Axes
  from "axes.json"
  rows 2

artifact readings: CSV
  from "data.csv"
  axes samples
  labels "id"
  rows 2

measurement measured: Vector[samples, m] {
  value readings["length"]
  noise gaussian(sigma = readings["sigma"])
}

theory same_length {
  param length: m
  predict demo.length = length
}

compare lengths_agree: measured ~ same_length
  at length = 1 m
  accept chi2 <= 4
  expect compared
  by gaussian_ldlt
"#;
    const AXES: &str = r#"{
  "schema_version": "plumb.axis_manifest/v1",
  "id": "samples",
  "items": [
    {"id": "first", "role": "demo.length", "unit": "m", "coordinate": "first"},
    {"id": "second", "role": "demo.length", "unit": "m", "coordinate": "second"}
  ]
}
"#;
    const AUDIT: &str = "theory starter {
  predict gravity.ppn_gamma_minus_one = 0
    assuming regime.ppn_metric
}

audit starter against std.gravity.cassini
";
    const LEAN: &str = "claim add_one: 1 + 1 == 2
  by lean \"proof.lean\"
";
    let files: &[(&str, &str)] = match template {
        Template::Basic => &[("main.plumb", BASIC)],
        Template::Data => &[
            ("main.plumb", DATA.trim_start()),
            ("data.csv", "id,length,sigma\nfirst,1,1\nsecond,2,1\n"),
            ("axes.json", AXES),
        ],
        Template::Audit => &[("main.plumb", AUDIT)],
        Template::Laboratory => &[
            (
                "candidate.plumb",
                include_str!("templates/laboratory/candidate.plumb"),
            ),
            ("lab.plumb", include_str!("templates/laboratory/lab.plumb")),
            (
                "models.plumb",
                include_str!("templates/laboratory/models.plumb"),
            ),
            (
                "study.plumb",
                include_str!("templates/laboratory/study.plumb"),
            ),
            (
                "synthetic.csv",
                include_str!("templates/laboratory/synthetic.csv"),
            ),
        ],
        Template::Lean => &[("main.plumb", LEAN), ("proof.lean", "by decide +kernel\n")],
    };
    let paths: Vec<_> = files.iter().map(|(name, _)| dir.join(name)).collect();
    for path in &paths {
        match path.symlink_metadata() {
            Ok(meta) if !force || meta.is_dir() => {
                return Err(CliError::Message(
                    2,
                    format!(
                        "starter path `{}` already exists. Use an empty directory or pass `--force` to replace starter files.",
                        path.display()
                    ),
                ));
            }
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
            Err(e) => {
                return Err(CliError::Message(
                    2,
                    format!("cannot inspect `{}`: {e}", path.display()),
                ));
            }
        }
    }
    fs::create_dir_all(dir).map_err(|e| (2, format!("cannot create `{}`: {e}", dir.display())))?;
    let staged: Vec<_> = files
        .iter()
        .map(|(_, text)| {
            let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
            tmp.write_all(text.as_bytes())?;
            Ok(tmp)
        })
        .collect::<std::io::Result<_>>()
        .map_err(|e| (3, e.to_string()))?;
    for (path, tmp) in paths.iter().zip(staged) {
        let write = if force {
            tmp.persist(path)
        } else {
            tmp.persist_noclobber(path)
        };
        write.map_err(|e| {
            let code = if e.error.kind() == std::io::ErrorKind::AlreadyExists {
                2
            } else {
                3
            };
            (
                code,
                format!("cannot write `{}`: {}", path.display(), e.error),
            )
        })?;
    }
    let task = if matches!(template, Template::Laboratory) {
        "discover"
    } else {
        "check"
    };
    let next = format!("plumb {task} {}", shell_path(&paths[0]));
    if json {
        print_json(&serde_json::json!({ "files": paths, "next": next }))?;
    } else {
        for path in &paths {
            println!("Created {}", path.display());
        }
        println!("Run `{next}`.");
    }
    Ok(())
}

struct AuditArgs {
    case: Option<String>,
    theory: Option<String>,
    scope: Option<String>,
    witness: Option<PathBuf>,
    fix: Option<PathBuf>,
    class: Option<(PathBuf, Option<String>)>,
    camb: Option<(PathBuf, Option<String>)>,
    camb_template_sha256: Option<String>,
}

fn output_hint(dir: &Path) -> String {
    let parent = shell_path(&dir.join("receipt.json"));
    format!(
        "help: pass a new directory (e.g. --out runs/attempt-2 --parent {parent}) or pass --force to overwrite."
    )
}

fn lock_error_message(err: &RunnerError, target: &Path) -> String {
    if let RunnerError::Loader(plumb::loader::LoaderError::LocalReferee { root, source, .. }) = err
        && (source.is_lock_error()
            || matches!(
                source.as_ref(),
                plumb::loader::LoaderError::MissingLocalScope(_)
            ))
    {
        return format!(
            "{err}\nhelp: verify the local referee and any edits are intentional, then run `plumb lock {}` to freeze it.",
            shell_path(root)
        );
    }
    if !err.is_lock_error() {
        return err.to_string();
    }
    let dir = match err {
        RunnerError::Loader(
            plumb::loader::LoaderError::MissingStdLock(path)
            | plumb::loader::LoaderError::MissingWorkspaceLock(path),
        ) => path.parent().map(Path::to_path_buf),
        _ if target.is_dir() => Some(target.to_path_buf()),
        _ => plumb::loader::find_workspace_root_for_file(target).ok(),
    };
    let Some(dir) = dir else {
        return err.to_string();
    };
    let name = if dir.ends_with("std") {
        "std/lock.json"
    } else {
        "plumb.lock"
    };
    format!(
        "{err}\nhelp: run `plumb lock {}` to update {name}.",
        shell_path(&dir)
    )
}

fn emit_static_error(
    json: bool,
    out: Option<&Path>,
    err: RunnerError,
    lock_target: Option<&Path>,
    force: bool,
    sink: &mut Out,
) -> CliError {
    let mut report = err.to_static_error_report();
    let diagnostics = matches!(err, RunnerError::Diagnostics { .. });
    let message = if err.is_attempt_exists() {
        out.map(|dir| format!("{err}\n{}", output_hint(dir)))
    } else if diagnostics {
        None
    } else {
        lock_target.map(|target| lock_error_message(&err, target))
    };
    if let Some(message) = message {
        report.message = message;
        if let [diagnostic] = report.diagnostics.as_mut_slice()
            && diagnostic.code.is_none()
        {
            diagnostic.message = report.message.clone();
            diagnostic.rendered = report.message.clone();
        }
    }
    if !json {
        return if diagnostics {
            CliError::Rendered(report.exit_code, report.message)
        } else {
            CliError::Message(report.exit_code, report.message)
        };
    }
    if !err.is_attempt_exists()
        && let Some(dir) = out
        && let Err(write_err) = write_diagnostics_atomic(dir, &report, force)
    {
        if !write_err.is_attempt_exists() {
            return CliError::Message(write_err.exit_code(), write_err.to_string());
        }
        report.message.push('\n');
        report.message.push_str(&output_hint(dir));
    }
    match sink.json(&report) {
        Ok(()) => CliError::Rendered(report.exit_code, String::new()),
        Err(error) => error,
    }
}

fn check_command(
    json: bool,
    offline: bool,
    target: PathBuf,
    args: CheckOptions,
    audit: Option<AuditArgs>,
    sink: &mut Out,
    cache: &mut CheckCache,
) -> Result<(), CliError> {
    let CheckOptions {
        no_cache,
        locked,
        force,
        out,
        std,
        parent,
        deny,
    } = args;
    let on_error = |error, sink: &mut Out| {
        let referee_error = matches!(
            &error,
            RunnerError::Loader(plumb::loader::LoaderError::LocalReferee { .. })
        );
        emit_static_error(
            json,
            out.as_deref(),
            error,
            (locked || audit.is_some() || referee_error).then_some(target.as_path()),
            force,
            sink,
        )
    };
    if let Err(err) = require_plumb_file(&target) {
        return Err(on_error(err, sink));
    }
    let std = std.or_else(default_std_root);
    let std_root = std.as_deref();
    let options = RunOptions {
        std_root,
        out_dir: out.as_deref(),
        boltzmann: audit.as_ref().and_then(|a| {
            if let Some((path, sha256)) = &a.camb {
                Some(BoltzmannPin::Camb(CambPin {
                    executable: BackendPin {
                        executable: path,
                        sha256: sha256.as_deref(),
                    },
                    template_sha256: a.camb_template_sha256.as_deref(),
                }))
            } else {
                a.class.as_ref().map(|(path, sha256)| {
                    BoltzmannPin::Class(BackendPin {
                        executable: path,
                        sha256: sha256.as_deref(),
                    })
                })
            }
        }),
        fix: audit.as_ref().and_then(|a| a.fix.as_deref()),
        parent: parent.as_deref(),
        cache: !no_cache,
        locked,
        offline,
        force,
    };
    let checked = match &audit {
        Some(AuditArgs {
            case: Some(case), ..
        }) => plumb::runner::run_experiment_in(&target, case, options, cache),
        Some(AuditArgs {
            theory,
            scope,
            witness,
            ..
        }) => run_audit_in(
            &target,
            AuditSelection {
                theory: theory.as_deref(),
                scope: scope.as_deref(),
                witness: witness.as_deref(),
            },
            options,
            cache,
        ),
        None => run_check_in(&target, options, cache),
    }
    .map_err(|error| on_error(error, sink))?;
    if json {
        if out.is_some() || parent.is_some() {
            sink.json(&checked.receipt)?;
        } else {
            sink.json(&checked.report)?;
        }
    } else {
        for d in &checked.report.diagnostics {
            eprint!("{}", render_diag(d, &checked.sources));
        }
        print!(
            "{}",
            render_live_summary(&checked.receipt.body, &checked.declared_limits)
        );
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
        return Err(if json {
            CliError::Rendered(1, String::new())
        } else {
            CliError::Message(1, format!("denied status matched: {}", matched.join(", ")))
        });
    }
    Ok(())
}

/// Which check or audit an inspection command runs before reporting on it.
#[derive(Args)]
struct Inspection {
    /// Run the named audit declared in the file.
    #[arg(long)]
    case: Option<String>,
    /// Audit this candidate theory (defaults to the only theory in the file).
    #[arg(long)]
    theory: Option<String>,
    /// Name of the frozen referee scope.
    #[arg(long)]
    scope: Option<String>,
    /// Path to a local standard library overriding embedded std.
    #[arg(long)]
    std: Option<PathBuf>,
    /// Require workspace inputs to match plumb.lock.
    #[arg(long)]
    locked: bool,
    /// Disable the private evaluation cache for this run.
    #[arg(long)]
    no_cache: bool,
    #[arg(skip)]
    offline: bool,
}

impl Inspection {
    /// Runs the audit when a theory or scope is named, and the module's checks otherwise.
    fn run(&self, target: &Path, cache: &mut CheckCache) -> Result<CheckRun, RunnerError> {
        self.run_with(target, cache, None)
    }

    fn options<'a>(&self, std_root: Option<&'a Path>) -> RunOptions<'a> {
        RunOptions {
            std_root,
            cache: !self.no_cache,
            locked: self.locked,
            offline: self.offline,
            ..RunOptions::default()
        }
    }

    fn run_with(
        &self,
        target: &Path,
        cache: &mut CheckCache,
        requirements: Option<&mut plumb::runner::inspection::Requirements>,
    ) -> Result<CheckRun, RunnerError> {
        require_plumb_file(target)?;
        let std = self.std.clone().or_else(default_std_root);
        plumb::runner::inspection::Selection {
            case: self.case.as_deref(),
            theory: self.theory.as_deref(),
            scope: self.scope.as_deref(),
        }
        .run_in(target, self.options(std.as_deref()), cache, requirements)
    }
}

fn require_plumb_file(target: &Path) -> Result<(), RunnerError> {
    if target.extension().and_then(|s| s.to_str()) == Some("plumb") {
        return Ok(());
    }
    Err(RunnerError::Validation(format!(
        "`{}` is not a `.plumb` module; Plumb checks `.plumb` files directly.",
        target.display()
    )))
}

fn axioms_command(
    json: bool,
    target: PathBuf,
    inspection: Inspection,
    obligation: Option<String>,
    sink: &mut Out,
    cache: &mut CheckCache,
) -> Result<(), CliError> {
    let on_error = |error, sink: &mut Out| {
        emit_static_error(json, None, error, Some(target.as_path()), false, sink)
    };
    let checked = inspection
        .run(&target, cache)
        .map_err(|error| on_error(error, sink))?;
    let findings = &checked.report.findings;
    let only = obligation
        .as_deref()
        .map(|name| {
            findings.get(name).map(|f| &f.assumptions).ok_or_else(|| {
                let message = if findings.is_empty() {
                    format!("nothing named `{name}` was checked; this file produced no findings.")
                } else {
                    format!(
                        "nothing named `{name}` was checked. Choose a claim, comparison or scope check: {}.",
                        findings.keys().cloned().collect::<Vec<_>>().join(", ")
                    )
                };
                on_error(RunnerError::Validation(message), sink)
            })
        })
        .transpose()?;
    let report =
        plumb::evaluate::ledger::axiom_report(findings.values().map(|f| &f.assumptions), only);
    if json {
        return sink.json(&report);
    }
    for d in &checked.report.diagnostics {
        eprint!("{}", render_diag(d, &checked.sources));
    }
    let mut header = format!("{:<12} {}", "plumb axioms", target.display());
    if let Some(scope) = &checked.receipt.body.scope_id {
        header.push_str(&format!("  scope={scope}"));
    }
    if let Some(obligation) = &obligation {
        header.push_str(&format!("  obligation={obligation}"));
    }
    println!("{header}");
    print!("{}", render_axioms(&report));
    Ok(())
}

fn goals_command(
    json: bool,
    target: PathBuf,
    inspection: Inspection,
    sink: &mut Out,
    cache: &mut CheckCache,
) -> Result<(), CliError> {
    let checked = inspection
        .run(&target, cache)
        .map_err(|error| emit_static_error(json, None, error, Some(&target), false, sink))?;
    let body = &checked.receipt.body;
    let status = body.audit_summary.as_ref().map(|s| s.status);
    if json {
        return sink.json(&serde_json::json!({
            "status": status,
            "open_goals": body.open_goals,
        }));
    }
    for d in &checked.report.diagnostics {
        eprint!("{}", render_diag(d, &checked.sources));
    }
    let mut header = format!("{:<12} {}", "plumb goals", target.display());
    if let Some(scope) = &body.scope_id {
        header.push_str(&format!("  scope={scope}"));
    }
    if let Some(status) = status {
        header.push_str(&format!("  status={}", status.as_str()));
    }
    println!("{header}");
    print!("{}", render_goals(&body.open_goals));
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn parity_command(
    json: bool,
    target: PathBuf,
    std: Option<PathBuf>,
    theory: String,
    scope: String,
    points: PathBuf,
    cache: bool,
    locked: bool,
    offline: bool,
) -> Result<(), CliError> {
    require_plumb_file(&target).map_err(|e| (e.exit_code(), e.to_string()))?;
    let std = std.or_else(default_std_root);
    let std_root = std.as_deref();
    let report = run_parity_with_options(
        &target, std_root, &theory, &scope, &points, cache, locked, offline,
    )
    .map_err(|e| (e.exit_code(), lock_error_message(&e, &target)))?;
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
                let metric = if let (Some(c), Some(ll)) = (&block.chi2, &block.log_likelihood) {
                    format!("chi2={c}  logL={ll}")
                } else if let (Some(hi), Some(llo)) = (&block.chi2_hi, &block.log_likelihood_lo) {
                    format!("chi2<={hi}  logL>={llo}")
                } else if block.disposition == "systematics_limited"
                    && let (Some(detail), Some(value)) = (
                        &block.detail,
                        block.excess.as_ref().or(block.relative_prediction.as_ref()),
                    )
                {
                    format!("{detail} = {value}")
                } else {
                    block.detail.clone().unwrap_or_default()
                };
                println!("  {:<36} {:<16} {metric}", id, block.disposition);
            }
        }
    }
    Ok(())
}
