use super::*;
use crate::syntax::ir::{AxesIdentity, AxesItem, ReleaseRows, SymbolId, symbol_id};

pub(super) fn register(
    p: &ResolvedProgram,
    arts: &BTreeMap<String, LoadedArtifact>,
    diags: &mut Vec<Diagnostic>,
) -> (
    BTreeMap<SymbolId, ReleaseRows>,
    BTreeMap<String, AxesIdentity>,
) {
    let mut report = |code: Code, span, msg| diags.push(error(code, span, msg, code.explanation()));
    let mut metadata = BTreeMap::<SymbolId, BTreeMap<String, AxesItem>>::new();
    for (name, art) in &p.artifacts {
        let Some(r) = &art.release else { continue };
        let release = &r.dotted();
        if art.kind != ArtifactKind::Axes {
            report(
                Code::ArtifactShapeMismatch,
                r.span,
                format!("only Axes can declare release `{release}`"),
            );
            continue;
        }
        let Some(LoadedArtifact::Axes(a, _)) = arts.get(name) else {
            continue;
        };
        let rows = metadata.entry(symbol_id(p, release)).or_default();
        let mut seen = BTreeSet::new();
        for item in &a.items {
            if !seen.insert(&item.id) || rows.get(&item.id).is_some_and(|old| old != item) {
                report(
                    Code::ReleaseRowConflict,
                    r.span,
                    format!(
                        "duplicate or inconsistent release row `{}` in `{name}`",
                        item.id
                    ),
                );
            }
            if item.object.is_some()
                && !p.releases.get(release).is_some_and(|r| r.objects.is_some())
            {
                report(
                    Code::ReleaseRowConflict,
                    r.span,
                    format!(
                        "row `{}` declares an object without an objects catalogue",
                        item.id
                    ),
                );
            }
            rows.insert(item.id.clone(), item.clone());
        }
    }
    let mut releases = BTreeMap::new();
    for (key, r) in &p.releases {
        if r.statement.trim().is_empty() {
            report(
                Code::ReleaseRowConflict,
                r.span,
                format!("release `{key}` needs a nonempty statement"),
            );
        }
        let id = symbol_id(p, key);
        releases.entry(id.clone()).or_insert_with(|| ReleaseRows {
            rows: metadata
                .remove(&id)
                .unwrap_or_default()
                .into_values()
                .collect(),
            covariance: r.covariance.as_ref().map(Path::dotted),
            catalogue: r.objects.as_ref().map(|o| symbol_id(p, &o.dotted())),
        });
    }
    let mut axes = BTreeMap::new();
    for (name, art) in &p.artifacts {
        let (Some(r), Some(LoadedArtifact::Axes(a, _))) = (&art.release, arts.get(name)) else {
            continue;
        };
        let release = symbol_id(p, &r.dotted());
        let Some(data) = releases.get(&release) else {
            continue;
        };
        let rows = a
            .items
            .iter()
            .map(|item| {
                data.rows
                    .binary_search_by(|row| row.id.cmp(&item.id))
                    .ok()
                    .and_then(|n| u32::try_from(n).ok())
            })
            .collect::<Option<Vec<_>>>();
        if let Some(rows) = rows {
            axes.insert(name.clone(), AxesIdentity { release, rows });
        } else {
            report(
                Code::ReleaseRowConflict,
                r.span,
                format!("manifest `{name}` exceeds the release row index range"),
            );
        }
    }
    let release_hashes: BTreeSet<_> = axes
        .keys()
        .filter_map(|key| match arts.get(key) {
            Some(LoadedArtifact::Axes(_, sha)) => Some(sha.as_str()),
            _ => None,
        })
        .collect();
    for (name, art) in &p.artifacts {
        let declared = art.axes.first().map(Path::dotted);
        let (embedded, rows): (_, Box<dyn Iterator<Item = &String>>) = match arts.get(name) {
            Some(LoadedArtifact::Table(t, _)) => (
                t.axis_manifest_sha256.as_deref(),
                Box::new(t.rows.iter().map(|row| &row.label)),
            ),
            Some(LoadedArtifact::Matrix(m, _)) => {
                (m.axis_manifest_sha256.as_deref(), Box::new(m.labels.iter()))
            }
            _ => continue,
        };
        if !embedded.is_some_and(|sha| release_hashes.contains(sha))
            && !declared.as_ref().is_some_and(|ax| axes.contains_key(ax))
        {
            continue;
        }
        if !declared.as_ref().filter(|ax|axes.contains_key(*ax)).and_then(|ax|arts.get(ax))
            .is_some_and(|a|matches!(a,LoadedArtifact::Axes(m,sha) if Some(sha.as_str()) == embedded && rows.eq(m.items.iter().map(|r|&r.id)))) {
            report(Code::ArtifactShapeMismatch,art.span,format!("artifact `{name}` must declare the release manifest matching its pinned row order"));
        }
    }
    for (key, r) in &p.releases {
        let Some(cov) = &r.covariance else { continue };
        let id = symbol_id(p, key);
        let name = cov.dotted();
        let n = releases[&id].rows.len();
        let valid = p.artifacts.get(&name).and_then(|art| art.axes.first()).is_some_and(|ax| {
            let ax = ax.dotted();
            axes.get(&ax).is_some_and(|a| a.release == id && a.rows.len() == n) &&
            (matches!((arts.get(&ax),arts.get(&name)),(Some(LoadedArtifact::Axes(a,sha)),Some(LoadedArtifact::Matrix(m,_))) if m.axis_manifest_sha256.as_deref() == Some(sha.as_str()) && m.labels.iter().eq(a.items.iter().map(|r| &r.id)) && m.entries.len()==n && m.entries.iter().all(|r|r.len()==n)) || matches!(arts.get(&name), Some(LoadedArtifact::Dense(d,_,_)) if d.shape==[n,n] && p.artifacts[&name].axes.iter().all(|a| matches!((arts.get(&a.dotted()),arts.get(&ax)), (Some(LoadedArtifact::Axes(_,s)),Some(LoadedArtifact::Axes(_,t))) if s==t))))
        });
        if !valid {
            report(
                Code::ArtifactShapeMismatch,
                cov.span,
                format!(
                    "covariance `{name}` must cover all {n} rows of release `{key}` in manifest order"
                ),
            );
        }
    }
    (releases, axes)
}
