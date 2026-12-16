use super::*;
use plumb_evaluate::roles::MAX_REDUCTION_HOPS;
use sha2::{Digest, Sha256};

#[derive(Default)]
pub struct Query<'a> {
    pub theory: Option<&'a str>,
    pub role: Option<&'a str>,
    pub observation: Option<&'a str>,
    pub scope: Option<&'a str>,
}

#[derive(Serialize)]
pub struct Report {
    pub entry: Option<String>,
    pub std_lock_sha256: String,
    pub catalogue_sha256: String,
    pub modules: usize,
    pub workspace_modules: Names,
    pub observation_count: usize,
    pub rule_count: usize,
    pub quantities: BTreeMap<String, Quantity>,
    pub premises: BTreeMap<String, Premise>,
    pub evaluated: bool,
    pub warnings: Names,
    pub theories: Vec<Search>,
    pub scope: Option<Scope>,
}

#[derive(Serialize)]
pub struct Search {
    pub theory: Option<String>,
    pub predictions: Names,
    pub seeds: Names,
    pub unconnected: Names,
    pub open_responses: Vec<Response>,
    pub candidates: Vec<Candidate>,
    pub matching_scopes: BTreeMap<String, MatchedScope>,
}

#[derive(Serialize)]
pub struct MatchedScope {
    pub matches: Names,
    pub other_observations: Names,
    pub open: Names,
}

#[derive(Serialize)]
pub struct Candidate {
    #[serde(flatten)]
    pub observation: Observation,
    pub reached_from: Names,
    pub overlap: Names,
    pub rules: Vec<Rule>,
    pub open_responses: Names,
    pub missing_predictions: Names,
    pub alternatives: Names,
    pub unresolved: Names,
    pub routes: Vec<Route>,
    pub route_limits: Names,
    pub next: &'static str,
}

fn select<'a>(
    kind: &str,
    query: &str,
    ids: impl Iterator<Item = &'a String>,
) -> Result<String, String> {
    let matches = ids
        .filter(|id| {
            id.as_str() == query || id.split_once("::").is_some_and(|(_, name)| name == query)
        })
        .collect::<Vec<_>>();
    match matches.as_slice() {
        [id] => Ok((*id).clone()),
        [] => Err(format!(
            "unknown {kind} `{query}` in the searched catalogue"
        )),
        _ => Err(format!(
            "ambiguous {kind} `{query}`. Use one of {}",
            matches.into_iter().cloned().collect::<Vec<_>>().join(", ")
        )),
    }
}

impl Sources {
    fn digest(&self) -> String {
        let mut hash = Sha256::new();
        let mut add = |s: &str| {
            hash.update((s.len() as u64).to_le_bytes());
            hash.update(s.as_bytes());
        };
        add(&self.std_lock_sha256);
        for (name, file) in &self.files {
            if !plumb_stdlib::is_std_module(name) {
                add(name);
                add(&file.text);
            }
        }
        for ((module, name), (_, digest)) in &self.axes {
            add(module);
            add(name);
            add(digest);
        }
        format!("{:x}", hash.finalize())
    }
}

pub fn discover(sources: &Sources, query: Query<'_>) -> Result<Report, String> {
    let mut index = Index::read(sources, query.scope)?;
    let role = query
        .role
        .map(|s| select("role", s, index.roles.keys()))
        .transpose()?;
    let obs = query
        .observation
        .map(|s| select("observation", s, index.observations.keys()))
        .transpose()?;
    let mut scope = query
        .scope
        .map(|s| {
            index
                .scopes
                .get(s)
                .cloned()
                .ok_or_else(|| format!("unknown scope `{s}` in the searched catalogue"))
        })
        .transpose()?;
    if let Some(group) = &mut scope {
        index.responses.retain(|r| group.members.contains(&r.scope));
        for member in &group.members {
            if Some(member.as_str()) == query.scope {
                continue;
            }
            let linked = index.scopes.get(member).ok_or_else(|| {
                format!("linked scope `{member}` is unavailable in the searched catalogue")
            })?;
            group.checks.extend(linked.checks.clone());
            group.open.extend(linked.open.clone());
        }
    }
    let filter = scope
        .as_ref()
        .map(|s| s.checks.values().flatten().cloned().collect::<Names>());
    if let (Some(id), Some(set)) = (&obs, &filter)
        && !set.contains(id)
    {
        return Err(format!("`{id}` does not occur in the selected scope"));
    }
    if let Some(t) = query.theory
        && !index.predictions.contains_key(t)
    {
        return Err(format!("unknown entry theory `{t}`"));
    }
    let mut theories = Vec::new();
    for (theory, predictions) in &index.predictions {
        if query.theory.is_none_or(|name| name == theory) {
            theories.push(index.search(
                Some(theory),
                predictions,
                role.as_ref(),
                obs.as_ref(),
                filter.as_ref(),
            ));
        }
    }
    if theories.is_empty() {
        if role.is_none() && obs.is_none() && scope.is_none() {
            return Err("no theory declared in the entry. Choose --role, --observation or --scope to search by declaration".into());
        }
        theories.push(index.search(
            None,
            &Names::new(),
            role.as_ref(),
            obs.as_ref(),
            filter.as_ref(),
        ));
    }
    if let Some(name) = query.scope {
        for theory in &mut theories {
            theory.matching_scopes.retain(|scope, _| scope == name);
        }
    }
    index.retain_definitions(&theories);
    Ok(Report {
        entry: sources.files.get(&sources.entry).map(|f| f.name.clone()),
        std_lock_sha256: sources.std_lock_sha256.clone(),
        catalogue_sha256: sources.digest(),
        modules: sources.modules.len(),
        workspace_modules: sources
            .modules
            .keys()
            .filter(|m| !plumb_stdlib::is_std_module(m))
            .cloned()
            .collect(),
        observation_count: index.observations.len(),
        rule_count: index.rules.values().map(Vec::len).sum(),
        quantities: index.roles,
        premises: index.premises,
        evaluated: false,
        warnings: index.warnings,
        theories,
        scope,
    })
}

impl Index {
    fn retain_definitions(&mut self, searches: &[Search]) {
        let mut roles = Names::new();
        let mut premises = Names::new();
        for search in searches {
            roles.extend(search.seeds.iter().cloned());
            roles.extend(search.predictions.iter().cloned());
            for r in &search.open_responses {
                roles.extend(r.inputs.iter().cloned());
                roles.insert(r.output.clone());
                premises.extend(r.requires.iter().cloned());
            }
            for c in &search.candidates {
                let o = &c.observation;
                roles.extend(o.roles.iter().cloned());
                premises.extend(o.requires.iter().chain(&o.assumes).cloned());
                for r in &c.rules {
                    roles.extend(r.inputs.iter().cloned());
                    roles.insert(r.output.clone());
                    premises.extend(r.requires.iter().chain(&r.grants).cloned());
                }
            }
        }
        let mut pending = roles.clone();
        while let Some(name) = pending.pop_first() {
            if let Some(role) = self.roles.get(&name) {
                for coordinate in &role.coordinates {
                    if roles.insert(coordinate.clone()) {
                        pending.insert(coordinate.clone());
                    }
                }
            }
        }
        self.roles.retain(|name, _| roles.contains(name));
        self.premises.retain(|name, _| premises.contains(name));
    }

    fn search(
        &self,
        theory: Option<&String>,
        predictions: &Names,
        role: Option<&String>,
        obs: Option<&String>,
        filter: Option<&Names>,
    ) -> Search {
        let seeds = role.map_or_else(|| predictions.clone(), |s| BTreeSet::from([s.clone()]));
        // Reachability needs just one affected input. Producing a value needs all of them.
        let mut reached: BTreeMap<String, Names> = seeds
            .iter()
            .map(|s| (s.clone(), BTreeSet::from([s.clone()])))
            .collect();
        let mut depth: BTreeMap<String, usize> =
            predictions.iter().map(|s| (s.clone(), 0)).collect();
        loop {
            let mut changed = false;
            for (output, rules) in &self.rules {
                for r in rules {
                    changed |= propagate(&mut reached, &r.inputs, output);
                    if let Some(n) = rule_depth(r, &depth)
                        && depth.get(output).is_none_or(|old| *old > n)
                    {
                        depth.insert(output.clone(), n);
                        changed = true;
                    }
                }
            }
            for r in &self.responses {
                changed |= propagate(&mut reached, &r.inputs, &r.output);
            }
            if !changed {
                break;
            }
        }
        let mut open_responses = BTreeMap::new();
        for r in &self.responses {
            if obs.is_none()
                && (filter.is_some() || r.inputs.iter().any(|k| reached.contains_key(k)))
            {
                open_responses.insert(r.id(), r.clone());
            }
        }
        let mut unconnected = seeds.clone();
        let mut candidates = vec![];
        for row in self.observations.values() {
            let reached_from: Names = row
                .roles
                .iter()
                .filter_map(|r| reached.get(r))
                .flatten()
                .cloned()
                .collect();
            unconnected.retain(|r| !reached_from.contains(r));
            if obs.is_some_and(|o| o != &row.id)
                || filter.is_some_and(|f| !f.contains(&row.id))
                || (obs.is_none() && filter.is_none() && reached_from.is_empty())
            {
                continue;
            }
            let mut candidate = Candidate {
                observation: row.clone(),
                reached_from,
                overlap: Names::new(),
                rules: vec![],
                open_responses: Names::new(),
                missing_predictions: Names::new(),
                alternatives: Names::new(),
                unresolved: Names::new(),
                routes: vec![],
                route_limits: Names::new(),
                next: "review_conditions_and_audit",
            };
            let mut pending = row.roles.clone();
            let mut visited = Names::new();
            while let Some(role) = pending.pop_first() {
                if !visited.insert(role.clone()) {
                    continue;
                }
                for r in self.responses.iter().filter(|r| r.output == role) {
                    candidate.open_responses.insert(r.id());
                    open_responses.insert(r.id(), r.clone());
                    if !predictions.contains(&role) {
                        pending.extend(r.inputs.iter().cloned());
                    }
                }
                if predictions.contains(&role) {
                    continue;
                }
                let Some(choices) = self.rules.get(&role) else {
                    candidate.missing_predictions.insert(role);
                    continue;
                };
                if choices.len() > 1 {
                    candidate.alternatives.insert(role.clone());
                }
                if !depth.contains_key(&role)
                    && choices
                        .iter()
                        .any(|r| r.inputs.iter().all(|i| depth.contains_key(i)))
                {
                    candidate.unresolved.insert(role.clone());
                }
                for rule in choices {
                    pending.extend(rule.inputs.iter().cloned());
                    candidate.rules.push(rule.clone());
                }
            }
            (candidate.routes, candidate.route_limits) = routes::alternatives(
                row,
                &seeds,
                predictions,
                &candidate.rules,
                candidate
                    .open_responses
                    .iter()
                    .map(|id| &open_responses[id]),
            );
            if row.roles.is_empty()
                || (candidate.missing_predictions.is_empty()
                    && row.roles.iter().any(|r| !depth.contains_key(r)))
            {
                candidate.unresolved.insert(row.id.clone());
            }
            candidate.next = if !candidate.open_responses.is_empty() {
                "review_open_response"
            } else if !candidate.unresolved.is_empty() || !candidate.route_limits.is_empty() {
                "inspect_unresolved_path"
            } else if !candidate.alternatives.is_empty() {
                "review_alternative_routes"
            } else if !candidate.missing_predictions.is_empty() {
                "supply_predictions"
            } else if row.blocks.is_empty() {
                "review_conditions_and_compare"
            } else {
                candidate.next
            };
            candidates.push(candidate);
        }
        let mut uses = BTreeMap::<String, Names>::new();
        for candidate in &candidates {
            let o = &candidate.observation;
            for source in o.sources.iter().chain([&o.id]) {
                uses.entry(source.clone()).or_default().insert(o.id.clone());
            }
        }
        for candidate in &mut candidates {
            let o = &candidate.observation;
            candidate.overlap = o
                .sources
                .iter()
                .chain([&o.id])
                .flat_map(|s| &uses[s])
                .filter(|id| **id != o.id)
                .cloned()
                .collect();
        }
        let found: Names = candidates
            .iter()
            .map(|c| c.observation.id.clone())
            .collect();
        let mut matching_scopes = BTreeMap::new();
        for (name, scope) in &self.scopes {
            let linked = scope
                .members
                .iter()
                .filter_map(|member| self.scopes.get(member));
            let observed: Names = linked
                .clone()
                .flat_map(|s| s.checks.values().flatten().cloned())
                .collect();
            let matches: Names = found.intersection(&observed).cloned().collect();
            if !matches.is_empty() {
                matching_scopes.insert(
                    name.clone(),
                    MatchedScope {
                        matches,
                        other_observations: observed.difference(&found).cloned().collect(),
                        open: linked.flat_map(|s| s.open.keys().cloned()).collect(),
                    },
                );
            }
        }
        Search {
            theory: theory.cloned(),
            matching_scopes,
            open_responses: open_responses.into_values().collect(),
            predictions: predictions.clone(),
            seeds,
            unconnected,
            candidates,
        }
    }
}

fn rule_depth(rule: &Rule, depth: &BTreeMap<String, usize>) -> Option<usize> {
    let hops = 1 + rule
        .inputs
        .iter()
        .try_fold(0, |d, k| Some(d.max(*depth.get(k)?)))?;
    (hops <= MAX_REDUCTION_HOPS).then_some(hops)
}

impl Response {
    pub(super) fn id(&self) -> String {
        format!("{}::{}", self.scope, self.name)
    }
}

fn propagate(reached: &mut BTreeMap<String, Names>, inputs: &Names, output: &str) -> bool {
    let origins: Names = inputs
        .iter()
        .filter_map(|s| reached.get(s))
        .flatten()
        .cloned()
        .collect();
    if origins.is_empty() {
        return false;
    }
    let seen = reached.entry(output.to_owned()).or_default();
    let before = seen.len();
    seen.extend(origins);
    before != seen.len()
}
