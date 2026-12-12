use super::*;
use crate::num::q_from_str;
use num_traits::Zero;
use plumb_domain::verdict::{AuditObservation, ObservationLineage, SelectionLineage};

/// An inherited formula keeps the same reading until an input it uses is overridden.
/// A grandchild that changes an unrelated member still reads the parent's statistic.
pub(super) fn member_origin(program: &ElaboratedProgram, receiver: &str, member: &str) -> SymbolId {
    let p = &program.resolved;
    let symbol = |owner: &str| {
        let (module, original) = symbol_id(p, owner);
        (module, format!("{original}.{member}"))
    };
    let Some(cached) = program
        .inherited_origins
        .get(&(receiver.to_owned(), member.to_owned()))
    else {
        return symbol(receiver);
    };
    cached
        .get_or_init(|| {
            let theory = &p.theories[receiver];
            let chain = p.theory_chain(theory);
            let mut nearest = chain
                .iter()
                .position(|t| t.name == theory.origins[member])
                .unwrap_or(0);
            let mut pending = vec![member.to_owned()];
            let mut seen = BTreeSet::new();
            while let Some(name) = pending.pop() {
                if nearest == 0 || !seen.insert(name.clone()) {
                    continue;
                }
                let Some(def) = theory.defs.get(&name) else {
                    continue;
                };
                let target = Target::Node(Node::TheoryDef(receiver.to_owned(), name));
                for step in children(p, Some(program), &Step::direct(target), true) {
                    let Target::Node(Node::TheoryDef(t, input) | Node::TheoryParam(t, input)) =
                        step.target
                    else {
                        continue;
                    };
                    if t != receiver || seen.contains(&input) {
                        continue;
                    }
                    let Some(owner) = theory.origins.get(&input) else {
                        continue;
                    };
                    let index = chain.iter().position(|t| t.name == *owner).unwrap_or(0);
                    if !varies(&def.body, &BTreeSet::from([input.as_str()]))
                        || (def.params.is_empty()
                            && !matches!(step.usage, NameUse::Call)
                            && crate::claims::independent_of_inputs(
                                p,
                                Some(theory),
                                &def.body,
                                [input.as_str()],
                            ))
                    {
                        continue;
                    }
                    nearest = nearest.min(index);
                    pending.push(input);
                }
            }
            symbol(&chain[nearest].name)
        })
        .clone()
}

#[derive(Default)]
#[doc(hidden)]
pub struct Identity {
    pub leaves: BTreeMap<DataLeaf, String>,
    tables: BTreeMap<TableOrigin, TableIdentity>,
    releases: BTreeMap<SymbolId, Mark<u32>>,
    coupled_rows: BTreeMap<SymbolId, BTreeSet<u32>>,
    objects: BTreeMap<SymbolId, Mark<String>>,
    fits: BTreeSet<String>,
    conventions: BTreeSet<String>,
    pub(super) empirical_definitions: BTreeSet<SymbolId>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum TableOrigin {
    Artifact(String),
    Literal(SymbolId),
}

#[derive(Default)]
struct TableIdentity {
    whole: Option<String>,
    columns: BTreeMap<String, String>,
}

fn common_entries<'a, K: Ord, V, W>(
    a: &'a BTreeMap<K, V>,
    b: &'a BTreeMap<K, W>,
) -> impl Iterator<Item = (&'a K, &'a V, &'a W)> {
    let (mut a, mut b) = (a.iter().peekable(), b.iter().peekable());
    std::iter::from_fn(move || {
        loop {
            let ((k, x), (l, y)) = (*a.peek()?, *b.peek()?);
            match k.cmp(l) {
                std::cmp::Ordering::Less => {
                    a.next();
                }
                std::cmp::Ordering::Greater => {
                    b.next();
                }
                std::cmp::Ordering::Equal => {
                    a.next();
                    b.next();
                    return Some((k, x, y));
                }
            }
        }
    })
}

#[derive(serde::Serialize)]
enum Mark<T> {
    Whole,
    Some(BTreeSet<T>),
}
impl<T: Ord> Default for Mark<T> {
    fn default() -> Self {
        Self::Some(BTreeSet::new())
    }
}

impl<T: Ord> Mark<T> {
    fn extend(&mut self, items: impl Iterator<Item = T>) {
        if let Self::Some(set) = self {
            set.extend(items);
        }
    }
    fn common<'a>(&'a self, other: &'a Self) -> Option<Box<dyn Iterator<Item = &'a T> + 'a>> {
        match (self, other) {
            (Self::Whole, Self::Whole) => None,
            (Self::Whole, Self::Some(v)) | (Self::Some(v), Self::Whole) => Some(Box::new(v.iter())),
            (Self::Some(a), Self::Some(b)) => Some(Box::new(a.intersection(b))),
        }
    }
}

fn qualified(module: &str, name: &str) -> String {
    if module == "<entry>" {
        name.to_owned()
    } else {
        format!("{module}.{name}")
    }
}

fn selected_tables(
    tables: BTreeMap<TableOrigin, TableIdentity>,
) -> BTreeMap<String, Option<BTreeSet<String>>> {
    tables
        .into_iter()
        .map(|(origin, table)| {
            let name = match origin {
                TableOrigin::Artifact(sha) => format!("sha256:{sha}"),
                TableOrigin::Literal((module, name)) => qualified(&module, &name),
            };
            (
                name,
                table
                    .whole
                    .is_none()
                    .then(|| table.columns.into_keys().collect()),
            )
        })
        .collect()
}

fn selections(
    program: &ElaboratedProgram,
    name: &str,
    canonical: &impl Fn(&str) -> String,
) -> Vec<SelectionLineage> {
    let mut result = Vec::new();
    let p = &program.resolved;
    let Some(obs) = p.observables.get(name) else {
        return result;
    };
    for stage in &obs.stages {
        let Stage::Select { mode, predicate } = &stage.node else {
            continue;
        };
        let mut steps = Vec::new();
        expr_steps(
            p,
            predicate,
            Lexical::default(),
            mode.predicate_locals(),
            true,
            &mut steps,
        );
        let mut walk = Leaves::new(program);
        let mut inputs = BTreeSet::new();
        walk.run(steps, |source| {
            inputs.insert(canonical(source));
        });
        for leaf in walk.out.leaves.into_keys() {
            if let DataLeaf::LiteralOrigin { module, name, .. } = leaf {
                inputs.insert(qualified(&module, &name));
            }
        }
        inputs.extend(walk.out.conventions);
        inputs.extend(walk.out.fits);
        result.push(SelectionLineage {
            observable: canonical(name),
            predicate: format!(
                "{} {}",
                plumb_syntax::parser::select_spelling(*mode),
                crate::compare::selection_predicate(p, *mode, predicate)
            ),
            inputs,
            tables: selected_tables(walk.out.tables),
        });
    }
    result
}

pub fn audit_observation(program: &ElaboratedProgram, path: &Path) -> AuditObservation {
    let name = path.dotted();
    let canonical = |key: &str| {
        let (module, name) = symbol_id(&program.resolved, key);
        qualified(&module, &name)
    };
    let symbol = match program.resolved.fit_target(&name) {
        Some((fit, _, Some(member))) => format!("{}.{member}", canonical(fit)),
        _ => canonical(&name),
    };
    let mut origins = BTreeSet::new();
    let mut selection_inputs = Vec::new();
    let mut walk = Leaves::new(program);
    walk.observable(&name, |upstream| {
        if origins.insert(canonical(upstream)) {
            selection_inputs.extend(selections(program, upstream, &canonical));
        }
    });
    origins.remove(&symbol);
    let identity = walk.out;
    let mut tags = BTreeSet::new();
    let mut definitions = BTreeSet::new();
    let mut prediction_inputs = BTreeSet::new();
    for leaf in identity.leaves.into_keys() {
        match leaf {
            DataLeaf::Opaque { tag } => {
                tags.insert(tag);
            }
            DataLeaf::LiteralOrigin {
                module,
                name,
                kind: LiteralOriginKind::Definition,
            } => {
                let id = qualified(&module, &name);
                if identity.empirical_definitions.contains(&(module, name)) {
                    definitions.insert(id);
                } else {
                    prediction_inputs.insert(id);
                }
            }
            _ => {}
        }
    }
    let tables = selected_tables(identity.tables);
    let releases = identity
        .releases
        .into_iter()
        .map(|(id, selection)| {
            let rows = match selection {
                Mark::Whole => None,
                Mark::Some(indices) => Some(
                    indices
                        .into_iter()
                        .map(|i| program.releases[&id].rows[i as usize].id.clone())
                        .collect(),
                ),
            };
            (qualified(&id.0, &id.1), rows)
        })
        .collect();
    let objects = identity
        .objects
        .into_iter()
        .map(|((module, name), selection)| {
            let ids = match selection {
                Mark::Whole => None,
                Mark::Some(ids) => Some(ids),
            };
            (qualified(&module, &name), ids)
        })
        .collect();
    AuditObservation {
        name,
        symbol,
        lineage: ObservationLineage {
            selections: selection_inputs,
            origins,
            tags,
            definitions,
            prediction_inputs,
            conventions: identity.conventions,
            fits: identity.fits,
            tables,
            releases,
            objects,
        },
    }
}

impl Identity {
    pub(crate) fn outcome_leaves(self) -> impl Iterator<Item = DataLeaf> {
        self.leaves.into_keys().filter(move |key| match key {
            DataLeaf::LiteralOrigin {
                kind: LiteralOriginKind::Definition,
                module,
                name,
            } => self
                .empirical_definitions
                .contains(&(module.clone(), name.clone())),
            DataLeaf::LiteralOrigin {
                kind: LiteralOriginKind::Lineage,
                ..
            }
            | DataLeaf::Opaque { .. } => false,
            _ => true,
        })
    }

    pub fn convention(&mut self, (module, name): SymbolId) {
        self.conventions.insert(qualified(&module, &name));
    }
    pub fn fit(&mut self, name: String) {
        self.fits.insert(name);
    }
    pub fn digests(&self) -> BTreeMap<String, String> {
        use sha2::{Digest, Sha256};
        fn hash(v: impl serde::Serialize) -> String {
            format!(
                "{:x}",
                Sha256::digest(serde_json::to_vec(&v).expect("identity encoding"))
            )
        }
        let mut result = BTreeMap::new();
        for ((m, r), rows) in &self.releases {
            result.insert(format!("release:{m}::{r}"), hash(rows));
        }
        for ((m, c), objects) in &self.objects {
            result.insert(format!("catalogue:{m}::{c}"), hash(objects));
        }
        for f in &self.fits {
            result.insert(format!("fit:{f}"), hash(f));
        }
        result.insert(
            "leaves".into(),
            hash(self.leaves.keys().collect::<Vec<_>>()),
        );
        result
    }

    pub fn leaf(&mut self, key: DataLeaf, label: String) {
        let table = match &key {
            DataLeaf::TableWhole { artifact_sha256 } => {
                Some((TableOrigin::Artifact(artifact_sha256.clone()), None))
            }
            DataLeaf::TableColumn {
                artifact_sha256,
                column,
            } => Some((TableOrigin::Artifact(artifact_sha256.clone()), Some(column))),
            DataLeaf::LiteralTable { table, column } => {
                Some((TableOrigin::Literal(table.clone()), column.as_ref()))
            }
            _ => None,
        };
        if let Some((origin, column)) = table {
            let table = self.tables.entry(origin).or_default();
            match column {
                Some(column) => {
                    table
                        .columns
                        .entry(column.clone())
                        .or_insert_with(|| label.clone());
                }
                None => {
                    table.whole.get_or_insert_with(|| label.clone());
                }
            }
        }
        self.leaves.entry(key).or_insert(label);
    }

    pub fn whole(&mut self, p: &ElaboratedProgram, id: SymbolId) {
        if let Some(c) = p.releases.get(&id).and_then(|r| r.catalogue.as_ref()) {
            self.objects.insert(c.clone(), Mark::Whole);
        }
        self.releases.insert(id, Mark::Whole);
    }
    pub fn axes(&mut self, p: &ElaboratedProgram, axes: &Path) {
        self.axes_named(p, &axes.dotted());
    }

    pub fn axes_named(&mut self, p: &ElaboratedProgram, name: &str) {
        let Some(ax) = p.axes_identity.get(name) else {
            return;
        };
        self.releases
            .entry(ax.release.clone())
            .or_default()
            .extend(ax.rows.iter().copied());
        let r = &p.releases[&ax.release];
        if let Some(name) = &r.covariance
            && let Some(axis) = p
                .resolved
                .artifacts
                .get(name)
                .and_then(|art| art.axes.first())
            && let Some(cov_rows) = p.axes_identity.get(&axis.dotted())
            && let Some(cov) = p.artifacts.get(name)
        {
            let selected: BTreeSet<_> = ax.rows.iter().copied().collect();
            let links = self.coupled_rows.entry(ax.release.clone()).or_default();
            let nonzero = |i: usize, j: usize| match cov {
                LoadedArtifact::Matrix(m, _) => m
                    .entries
                    .get(i)
                    .and_then(|row| row.get(j))
                    .and_then(|s| q_from_str(s))
                    .is_none_or(|q| !q.is_zero()),
                LoadedArtifact::Dense(m, _, _) if m.shape == [cov_rows.rows.len(); 2] => {
                    m.data[i * m.shape[1] + j] != 0.
                }
                _ => true,
            };
            for (i, row) in cov_rows
                .rows
                .iter()
                .enumerate()
                .filter(|(_, row)| selected.contains(row))
            {
                for (j, &other) in cov_rows.rows.iter().enumerate() {
                    if *row != other && (nonzero(i, j) || nonzero(j, i)) {
                        links.insert(other);
                    }
                }
            }
        }
        if let Some(c) = &r.catalogue {
            self.objects.entry(c.clone()).or_default().extend(
                ax.rows
                    .iter()
                    .filter_map(|&i| r.rows[i as usize].object.clone()),
            );
        }
    }
}

#[derive(Debug)]
pub struct OverlapRefusal {
    pub detail: String,
    pub measures: plumb_domain::Measures,
}

fn refusal(
    class: &str,
    scope: Option<(&str, &SymbolId)>,
    ids: impl Iterator<Item = String>,
) -> Option<OverlapRefusal> {
    let mut count = 0;
    let mut first = Vec::new();
    for id in ids {
        count += 1;
        if first.len() < 8 {
            first.push(id);
        }
    }
    if count == 0 {
        return None;
    }
    let first = first.join(", ");
    let mut measures = plumb_domain::Measures::from([
        ("overlap.class".into(), class.into()),
        ("overlap.count".into(), count.to_string().into()),
        ("overlap.first".into(), first.clone().into()),
    ]);
    if let Some((kind, (module, name))) = scope {
        let id = qualified(module, name);
        measures.insert(format!("overlap.{kind}"), id.into());
    }
    Some(OverlapRefusal {
        detail: first,
        measures,
    })
}

#[derive(Default)]
struct MatchedLeaves {
    count: usize,
    first: BTreeMap<String, String>,
}
impl MatchedLeaves {
    fn add(&mut self, id: String, label: &str) {
        self.count += 1;
        self.first.insert(id, label.to_owned());
        if self.first.len() > 8 {
            self.first.pop_last();
        }
    }
    fn finish(self, class: &str) -> Option<OverlapRefusal> {
        let detail = self.first.values().cloned().collect::<Vec<_>>().join(", ");
        let mut hit = refusal(class, None, self.first.into_keys())?;
        hit.measures
            .insert("overlap.count".into(), self.count.to_string().into());
        hit.detail = detail;
        Some(hit)
    }
}

pub(super) fn overlap(p: &ElaboratedProgram, a: &Identity, b: &Identity) -> Option<OverlapRefusal> {
    for (id, rows, other) in common_entries(&a.releases, &b.releases) {
        let release = &p.releases[id];
        let ids = match rows.common(other) {
            Some(common) => common
                .map(|i| release.rows[*i as usize].id.clone())
                .collect::<Vec<_>>(),
            None if release.rows.is_empty() => vec![id.1.clone()],
            None => release.rows.iter().map(|r| r.id.clone()).collect(),
        };
        if let Some(hit) = refusal("Duplicate", Some(("release", id)), ids.into_iter()) {
            return Some(hit);
        }
    }
    if let Some(hit) = refusal("Duplicate", None, a.fits.intersection(&b.fits).cloned()) {
        return Some(hit);
    }
    let mut duplicate = MatchedLeaves::default();
    let mut shared = MatchedLeaves::default();
    for (origin, left, right) in common_entries(&a.tables, &b.tables) {
        let id = match origin {
            TableOrigin::Artifact(sha) => sha.clone(),
            TableOrigin::Literal((module, name)) => qualified(module, name),
        };
        match (&left.whole, &right.whole) {
            (Some(label), Some(_)) => duplicate.add(id, label),
            (Some(_), None) | (None, Some(_)) => {
                let subset = if left.whole.is_some() { right } else { left };
                for (col, label) in &subset.columns {
                    duplicate.add(format!("{id}#{col}"), label);
                }
            }
            (None, None) => {
                for (col, label, _) in common_entries(&left.columns, &right.columns) {
                    duplicate.add(format!("{id}#{col}"), label);
                }
            }
        }
    }
    for (key, label, _) in common_entries(&a.leaves, &b.leaves) {
        match key {
            DataLeaf::Opaque { tag } => shared.add(tag.clone(), label),
            DataLeaf::LiteralOrigin { module, name, kind } => {
                let id = qualified(module, name);
                match kind {
                    LiteralOriginKind::Value => duplicate.add(id, label),
                    LiteralOriginKind::Definition => {
                        let key = (module.clone(), name.clone());
                        if a.empirical_definitions.contains(&key)
                            || b.empirical_definitions.contains(&key)
                        {
                            duplicate.add(id, label);
                        }
                    }
                    LiteralOriginKind::Lineage => shared.add(id, label),
                }
            }
            _ => {}
        }
    }
    if let Some(hit) = duplicate
        .finish("Duplicate")
        .or_else(|| shared.finish("SharedLineage"))
    {
        return Some(hit);
    }
    for (id, objects, other) in common_entries(&a.objects, &b.objects) {
        let hit = match objects.common(other) {
            Some(ids) => refusal("SharedObjects", Some(("catalogue", id)), ids.cloned()),
            None => refusal(
                "SharedObjects",
                Some(("catalogue", id)),
                std::iter::once("*".into()),
            ),
        };
        if hit.is_some() {
            return hit;
        }
    }
    for (id, links, mark) in common_entries(&a.coupled_rows, &b.releases) {
        if let Mark::Some(right) = mark
            && let Some(hit) = refusal(
                "ReleaseCoupled",
                Some(("release", id)),
                links
                    .intersection(right)
                    .map(|i| p.releases[id].rows[*i as usize].id.clone()),
            )
        {
            return Some(hit);
        }
    }
    None
}
