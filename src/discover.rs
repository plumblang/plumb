use super::{CliError, Out, RunnerError, default_std_root, emit_static_error, require_plumb_file};
use plumb::check::discover::{Query, Report, discover};
use std::path::PathBuf;

#[derive(clap::Args, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Args {
    /// A candidate. Omit to look up a role, observation or scope in the standard library.
    target: Option<PathBuf>,
    /// Restrict the search to one theory declared in the entry.
    #[arg(long)]
    theory: Option<String>,
    /// Trace just this physical role (name or module::name).
    #[arg(long)]
    role: Option<String>,
    /// Work backwards from one observation across the entry theories.
    #[arg(long)]
    observation: Option<String>,
    /// Show the scope's observation requirements, including disconnected ones.
    #[arg(long)]
    scope: Option<String>,
    /// Search other source modules pinned in this workspace as well.
    #[arg(long)]
    #[serde(default)]
    include_workspace: bool,
    /// Use a pinned local standard library.
    #[arg(long)]
    std: Option<PathBuf>,
}

pub fn command(args: Args, json: bool, out: &mut Out) -> Result<(), CliError> {
    let std = args.std.or_else(default_std_root);
    let report = args
        .target
        .as_deref()
        .map(require_plumb_file)
        .transpose()
        .and_then(|_| {
            let sources = plumb::loader::discovery::read(
                args.target.as_deref(),
                std.as_deref(),
                args.include_workspace,
            )?;
            discover(
                &sources,
                Query {
                    theory: args.theory.as_deref(),
                    role: args.role.as_deref(),
                    observation: args.observation.as_deref(),
                    scope: args.scope.as_deref(),
                },
            )
            .map_err(RunnerError::Validation)
        })
        .map_err(|err| emit_static_error(json, None, err, args.target.as_deref(), false, out))?;
    if json {
        out.json(&report)
    } else {
        render(&report);
        Ok(())
    }
}

fn render(report: &Report) {
    println!(
        "Searched {} modules, {} observations and {} rule outputs. No values evaluated.",
        report.modules, report.observation_count, report.rule_count
    );
    for warning in &report.warnings {
        println!("  Warning  {warning}");
    }
    if let Some(scope) = &report.scope {
        for (name, reason) in &scope.open {
            println!("  Open  {name}  {reason}");
        }
    }
    for t in &report.theories {
        println!(
            "\n{}  ·  {} candidate observations",
            t.theory.as_deref().unwrap_or("Role search"),
            t.candidates.len()
        );
        for r in &t.open_responses {
            println!(
                "  Open {} response  {}::{}  ({}:{})",
                r.kind.as_str(),
                r.scope,
                r.name,
                r.location.file,
                r.location.line
            );
            println!(
                "    {} → {}",
                r.inputs.iter().cloned().collect::<Vec<_>>().join(", "),
                r.output
            );
            println!("    {}", r.question);
            for assumption in &r.requires {
                println!("    Requires  {assumption}");
            }
        }
        for c in &t.candidates {
            let o = &c.observation;
            println!("  {}  ({}:{})", o.id, o.location.file, o.location.line);
            if !c.overlap.is_empty() {
                println!(
                    "    Shared source with  {}",
                    c.overlap.iter().cloned().collect::<Vec<_>>().join(", ")
                );
            }
            for r in &c.rules {
                println!("    via {} → {}", r.id, r.output);
                println!("      = {}", r.expression);
                for p in &r.requires {
                    println!("    Rule requires  {p}");
                }
                for p in &r.validity {
                    println!("    Valid when  {p}");
                }
            }
            for (i, route) in c.routes.iter().enumerate() {
                let used = if route.uses_seeds.is_empty() && !t.seeds.is_empty() {
                    "  (does not use the selected change)"
                } else {
                    ""
                };
                println!("    Route {}{used}", i + 1);
                for rule in route.via_rules.values() {
                    println!("      Use rule  {rule}");
                }
                for role in &route.add_predictions {
                    let unit = report.quantities.get(role).map_or("?", |q| q.unit.as_str());
                    println!("      Missing prediction  {role}  ({unit})");
                }
                for (role, question) in &route.define_responses {
                    println!("      Supply response  {question} → {role}");
                }
                for premise in &route.review_premises {
                    println!("      Review  {premise}");
                }
            }
            for limit in &c.route_limits {
                println!("    Incomplete route search  {limit}");
            }
            for role in &c.alternatives {
                println!("    Alternative routes  {role}");
            }
            for role in &c.unresolved {
                println!("    Unresolved  {role}");
            }
            for premise in &o.requires {
                println!("    Requires  {premise}");
            }
            for block in &o.blocks {
                println!("    Check  {block}");
            }
            println!("    Next  {}", c.next.replace('_', " "));
        }
        for r in &t.unconnected {
            println!("  No path to a measurement in this catalogue  {r}");
        }
        for (name, scope) in &t.matching_scopes {
            println!(
                "  Review --scope {name}  ({} matches, {} other observations, {} open questions)",
                scope.matches.len(),
                scope.other_observations.len(),
                scope.open.len()
            );
        }
    }
}
