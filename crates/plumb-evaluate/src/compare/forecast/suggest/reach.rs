use super::*;
use plumb_syntax::ast::ScopeEntry;
use std::collections::VecDeque;

#[derive(Serialize)]
pub struct Response {
    pub kind: plumb_domain::goals::ResponseKind,
    pub inputs: Names,
    pub output: String,
    pub requires: Names,
    pub question: String,
}

// One connected input justifies a search. Only a complete, checked plan supplies a prediction.
pub(super) fn reached_roles(
    p: &ResolvedProgram,
    theory: &ResolvedTheory,
    responses: &mut BTreeMap<String, Response>,
) -> BTreeMap<String, Names> {
    let ids = |paths: &[Path]| -> Names {
        paths
            .iter()
            .map(|path| canonical(p, &path.dotted()))
            .collect()
    };
    let mut edges = BTreeMap::<String, BTreeSet<(String, Option<String>)>>::new();
    let mut roots: Names = prediction_targets(p, theory)
        .iter()
        .map(|name| canonical(p, name))
        .collect();
    for rule in p.reductions.values() {
        let outputs = ids(&rule.targets);
        if rule.inputs.is_empty() {
            roots.extend(outputs);
        } else {
            for input in ids(&rule.inputs) {
                edges
                    .entry(input)
                    .or_default()
                    .extend(outputs.iter().map(|role| (role.clone(), None)));
            }
        }
    }
    let mut questions = BTreeMap::new();
    for scope in p.scopes.values() {
        for entry in &scope.entries {
            let ScopeEntry::Open {
                name,
                response: Some(r),
                phenomenon,
            } = &entry.node
            else {
                continue;
            };
            let id = scope.block_id(&name.dotted());
            let response = Response {
                kind: r.kind,
                inputs: ids(&r.inputs),
                output: canonical(p, &r.output.dotted()),
                requires: ids(&r.requires),
                question: phenomenon.value.clone(),
            };
            for input in &response.inputs {
                edges
                    .entry(input.clone())
                    .or_default()
                    .insert((response.output.clone(), Some(id.clone())));
            }
            questions.insert(id, response);
        }
    }

    let mut queue: VecDeque<_> = roots.iter().cloned().collect();
    let mut reached: BTreeMap<_, Names> =
        roots.into_iter().map(|role| (role, Names::new())).collect();
    while let Some(input) = queue.pop_front() {
        let Some(outputs) = edges.get(&input) else {
            continue;
        };
        let upstream = reached[&input].clone();
        for (output, via) in outputs {
            let first = !reached.contains_key(output);
            let gaps = reached.entry(output.clone()).or_default();
            let before = gaps.len();
            gaps.extend(upstream.iter().cloned());
            if let Some(id) = via {
                gaps.insert(id.clone());
                if let Some(response) = questions.remove(id) {
                    responses.insert(id.clone(), response);
                }
            }
            if first || gaps.len() != before {
                queue.push_back(output.clone());
            }
        }
    }
    reached
}
