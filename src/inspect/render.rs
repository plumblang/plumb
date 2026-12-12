use plumb::check::inspect::{Detail, Impact, Inheritance, Inspection, Layer, Node, Stage, Value};
use plumb::domain::Disposition;
use plumb::syntax::elab::dim_text;
use std::collections::BTreeMap;

type Nodes<'a> = BTreeMap<&'a str, &'a Node>;

fn name<'a>(nodes: &Nodes<'a>, id: &'a str) -> &'a str {
    nodes.get(id).map_or(id, |n| n.name.as_str())
}

fn location(node: &Node) -> String {
    node.location
        .as_ref()
        .map(|l| format!("  {}:{}:{}", l.file, l.line, l.column))
        .unwrap_or_default()
}

fn finding(node: &Node) -> String {
    node.finding
        .as_ref()
        .map(|f| match &f.disposition {
            Disposition::Blocked { reason, .. } => {
                format!("  [current blocked, {}]", reason.as_str())
            }
            d => format!("  [current {}]", d.class_key()),
        })
        .unwrap_or_default()
}

fn label(node: &Node) -> String {
    let prefix = match node.detail {
        Detail::Prediction { .. } => "predict ",
        Detail::Bridge { .. } => "bridge ",
        Detail::RuleArm { .. } => "rule ",
        Detail::Fit { .. } => "fit ",
        Detail::Claim { .. } => "claim ",
        Detail::Comparison { .. } => "compare ",
        _ => "",
    };
    match &node.case {
        Some(case) if matches!(node.detail, Detail::Audit { .. }) => format!("audit {case}"),
        Some(case) => format!("{prefix}{} ({case})", node.name),
        None => format!("{prefix}{}", node.name),
    }
}

fn trace(impact: &Impact, nodes: &Nodes<'_>) {
    let root = nodes[impact.symbol.as_str()];
    println!("Possible impact of {}{}", label(root), location(root));
    println!("Reverse dependencies only. No change has been evaluated.");
    if impact.possible.is_empty() {
        println!("No dependents in this program.");
    }
    for dep in &impact.possible {
        let n = nodes[dep.id.as_str()];
        println!(
            "  {}  {}  via {}{}{}",
            dep.distance,
            label(n),
            label(nodes[dep.via.as_str()]),
            finding(n),
            location(n)
        );
    }
    let count = impact.obligations.len();
    println!(
        "{count} dependent obligation{}, {} evaluated on the current inputs",
        if count == 1 { "" } else { "s" },
        impact.currently_evaluated.len()
    );
}

fn quantity(node: &Node) -> String {
    let Some(q) = &node.quantity else {
        return String::new();
    };
    let ty =
        q.ty.clone()
            .or_else(|| q.dimension.as_ref().map(dim_text))
            .map(|s| format!(" [{s}]"))
            .unwrap_or_default();
    let expr = q
        .expression
        .as_ref()
        .or(q.source.as_ref())
        .map(|s| format!(" = {s}"))
        .unwrap_or_default();
    let value = match &q.coherent_value {
        Some(Value::Exact {
            coefficient,
            pi_power: 0,
        }) => format!("  (coherent {coefficient})"),
        Some(Value::Exact {
            coefficient,
            pi_power,
        }) => format!("  (coherent {coefficient} × π^{pi_power})"),
        Some(Value::Enclosure { lo, hi }) => format!("  (coherent [{lo}, {hi}])"),
        None => String::new(),
    };
    let parameters = match &node.detail {
        Detail::Definition { parameters, .. } if !parameters.is_empty() => {
            let args = parameters
                .iter()
                .map(|arg| format!("{} [{}]", arg.name, arg.ty))
                .collect::<Vec<_>>();
            format!("({})", args.join(", "))
        }
        Detail::Prediction { binders, .. } if !binders.is_empty() => {
            format!("({})", binders.join(", "))
        }
        _ => String::new(),
    };
    let mut result = format!("{parameters}{ty}{expr}{value}");
    match &node.detail {
        Detail::Parameter {
            domain: Some(domain),
            ..
        } => result.push_str(&format!(" in [{}, {}]", domain.lo, domain.hi)),
        Detail::Parameter {
            backend: Some(backend),
            ..
        } => result.push_str(&format!(" from {backend}")),
        Detail::Definition {
            valid_when, fixed, ..
        } => {
            if let Some(guard) = valid_when {
                result.push_str(&format!(" when {guard}"));
            }
            if let Some(f) = fixed {
                result.push_str(&format!(" fixed from {} assuming {}", f.source, f.premise));
            }
        }
        _ => {}
    }
    result
}

fn stages(items: &[Stage]) {
    for s in items {
        match s {
            Stage::Value { .. } => {}
            Stage::Transform { variable, body } => println!("    transform {variable} → {body}"),
            Stage::Shared(s) => println!("    shared {} along {}", s.systematic, s.along),
            Stage::Bounded { name, bound, along } => {
                println!("    bounded {name} {bound} along {along}")
            }
            Stage::Noise {
                model, assuming, ..
            } => {
                println!("    noise {model}");
                if !assuming.is_empty() {
                    println!("    assuming {}", assuming.join(", "));
                }
            }
            Stage::NoNoise { assuming } if assuming.is_empty() => println!("    noise none"),
            Stage::NoNoise { assuming } => {
                println!("    noise none assuming {}", assuming.join(", "))
            }
            Stage::Select { mode, predicate } => println!("    {mode} {predicate}"),
            Stage::Conditioned {
                on,
                valid_when,
                requires,
            } => {
                println!("    conditioned on {on}");
                if !requires.is_empty() {
                    println!("    requires {}", requires.join(", "));
                }
                if let Some(guard) = valid_when {
                    println!("    valid when {guard}");
                }
            }
            Stage::DerivedFrom { sources } => println!("    derived from {}", sources.join(", ")),
            Stage::Assuming { premises } => println!("    assuming {}", premises.join(", ")),
            Stage::Supersedes { target, .. } => println!("    supersedes {target}"),
        }
    }
}

pub(super) fn show(report: &Inspection) {
    for requirement in &report.missing_backend_evidence {
        let run = requirement.case.as_deref().unwrap_or(&report.entry);
        println!("Findings withheld for {run} ({})", requirement.message);
    }
    let nodes: Nodes<'_> = report
        .graph
        .nodes
        .iter()
        .map(|n| (n.id.as_str(), n))
        .collect();
    if let Some(impact) = &report.impact {
        trace(impact, &nodes);
        return;
    }
    println!(
        "{}  ·  {} nodes, {} links",
        report.entry,
        nodes.len(),
        report.graph.edges.len()
    );
    for theory in &report.theories {
        let parent = theory
            .extends
            .as_ref()
            .map(|id| format!(" extends {}", name(&nodes, id)))
            .unwrap_or_default();
        println!(
            "\ntheory {}{parent}{}",
            theory.name,
            location(nodes[theory.id.as_str()])
        );
        for (kind, members) in [
            ("parameter", &theory.parameters),
            ("def", &theory.definitions),
            ("predict", &theory.predictions),
        ] {
            for member in members {
                let Some(n) = nodes.get(member.node.as_str()) else {
                    continue;
                };
                let origin = match member.status {
                    Inheritance::Declared => "declared".to_owned(),
                    Inheritance::Inherited => {
                        format!("inherited from {}", name(&nodes, &member.declared_by))
                    }
                    Inheritance::Overridden => format!(
                        "overrides {}",
                        name(&nodes, member.overrides.as_deref().unwrap_or_default())
                    ),
                };
                let mixin = member
                    .mixin
                    .as_ref()
                    .map(|id| format!(" via {}", name(&nodes, id)))
                    .unwrap_or_default();
                println!(
                    "  {kind} {}{}  ({origin}{mixin}){}",
                    member.name,
                    quantity(n),
                    location(n)
                );
                if let Detail::Prediction { grants, shifts, .. } = &n.detail {
                    if !grants.is_empty() {
                        let grants = grants.iter().map(|g| name(&nodes, g)).collect::<Vec<_>>();
                        println!("    assuming {}", grants.join(", "));
                    }
                    for shift in shifts {
                        println!(
                            "    shared {} along {}",
                            name(&nodes, &shift.systematic),
                            shift.along
                        );
                    }
                }
            }
        }
        for id in &theory.constraints {
            if let Detail::Constraint { predicate, .. } = &nodes[id.as_str()].detail {
                println!("  where {predicate}");
            }
        }
        for id in &theory.premises {
            println!("  premise {}", name(&nodes, id));
        }
        for id in &theory.without {
            println!("  without {}", name(&nodes, id));
        }
        for id in &theory.relaxed {
            println!("  relaxed {}", name(&nodes, id));
        }
        for (role, error) in &theory.unresolved {
            println!("  unresolved {role}  {error}");
        }
    }
    println!("\nInputs and checks");
    for n in nodes.values() {
        match &n.detail {
            Detail::Observable {
                layer,
                stages: items,
            } => {
                let label = match layer {
                    Layer::Measurement => "measurement",
                    Layer::Inference => "inference",
                    Layer::Prediction => "prediction",
                };
                println!("  {label} {}{}{}", n.name, quantity(n), location(n));
                stages(items);
            }
            Detail::Definition {
                theory: None,
                specialization_of: None,
                ..
            } => {
                println!("  def {}{}{}", n.name, quantity(n), location(n))
            }
            Detail::Data { path, sha256 } => println!(
                "  data {path}  {}",
                sha256.as_deref().unwrap_or("digest unavailable")
            ),
            Detail::Audit {
                theory,
                scope,
                fixed,
                free,
                ..
            } => {
                println!(
                    "  {}  {} against {}",
                    label(n),
                    name(&nodes, theory),
                    name(&nodes, scope)
                );
                for (id, value) in fixed {
                    println!("    fix {id} = {value}");
                }
                for id in free {
                    println!("    free {id}");
                }
            }
            Detail::Rule {
                inputs, valid_when, ..
            } => {
                println!("  rule {} from {}", n.name, inputs.join(", "));
                for guard in valid_when {
                    println!("    valid when {guard}");
                }
            }
            Detail::FitOutput { .. } => println!("    emit {}{}", n.name, quantity(n)),
            Detail::Claim { checker, goal, .. } => {
                println!(
                    "  {}  {goal} by {checker}{}{}",
                    label(n),
                    finding(n),
                    location(n)
                )
            }
            Detail::Comparison { checker, model, .. } => {
                println!(
                    "  {}  against {model} by {checker}{}{}",
                    label(n),
                    finding(n),
                    location(n)
                )
            }
            _ if n.detail.is_obligation() => {
                println!("  {}{}{}", label(n), finding(n), location(n))
            }
            _ => {}
        }
    }
    println!("Current native findings only. External proofs and backends were not run.");
}
