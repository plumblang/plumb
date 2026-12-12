use super::{Families, Study, Symbols};
use plumb_domain::verdict::AuditObservation;
use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Kind {
    Observation,
    Definition,
    Fit,
    Tag,
    Table,
    Release,
    Catalogue,
}

impl Kind {
    fn study_key(self, id: &str) -> Cow<'_, str> {
        match self {
            Self::Fit => id.trim_start_matches("<entry>::").replace("::", ".").into(),
            _ => id.into(),
        }
    }
}

fn valid_digest(digest: &str) -> bool {
    digest.len() == 64
        && digest
            .bytes()
            .all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'))
}

// None denotes the whole source. A joint core uses the union of its members' selections.
type Selection<'a> = Option<BTreeSet<&'a str>>;

#[derive(Default)]
pub(super) struct Inputs<'a>(BTreeMap<(Kind, &'a str), Selection<'a>>);

impl<'a> Inputs<'a> {
    pub fn overlaps(&self, other: &Self) -> bool {
        self.0.iter().any(|(key, left)| {
            other.0.get(key).is_some_and(|right| match (left, right) {
                (Some(a), Some(b)) => !a.is_disjoint(b),
                _ => true,
            })
        })
    }

    fn insert(&mut self, kind: Kind, id: &'a str, selection: Option<&'a BTreeSet<String>>) {
        let used = self
            .0
            .entry((kind, id))
            .or_insert_with(|| Some(BTreeSet::new()));
        match (used.as_mut(), selection) {
            (Some(values), Some(items)) => values.extend(items.iter().map(String::as_str)),
            _ => *used = None,
        }
    }

    pub fn identify(
        &mut self,
        study: &Study,
        names: Symbols,
        observation: &'a AuditObservation,
        families: &mut Families,
    ) -> bool {
        let AuditObservation {
            symbol, lineage, ..
        } = observation;
        let trusted = names.includes(symbol);
        let mut known = trusted && study.reviewed.contains(symbol);
        let mut assigned = false;
        let mut record = |kind, id: &'a str, selection: Option<&'a BTreeSet<String>>| {
            if id.trim().is_empty() || selection.is_some_and(BTreeSet::is_empty) {
                known = false;
                return;
            }
            if kind == Kind::Table
                && let Some(digest) = id.strip_prefix("sha256:")
            {
                // Raw columns, like literal values, are reviewed with their observation.
                if valid_digest(digest) {
                    self.insert(kind, id, selection);
                } else {
                    known = false;
                }
                return;
            }
            let path = kind.study_key(id);
            if !trusted && !names.includes(&path) {
                return;
            }
            self.insert(kind, id, selection);
            if let Some(ids) = study.identities.get(path.as_ref()) {
                assigned |= !ids.is_empty();
                families.extend(ids.iter().cloned());
            } else if kind != Kind::Observation || id != symbol {
                known = false;
            }
        };
        record(Kind::Observation, symbol, None);
        for (kind, keys) in [
            (Kind::Observation, &lineage.origins),
            (Kind::Definition, &lineage.definitions),
            (Kind::Tag, &lineage.tags),
            (Kind::Fit, &lineage.fits),
        ] {
            for key in keys {
                record(kind, key, None);
            }
        }
        for (kind, selections) in [
            (Kind::Table, &lineage.tables),
            (Kind::Release, &lineage.releases),
            (Kind::Catalogue, &lineage.objects),
        ] {
            for (key, selected) in selections {
                record(kind, key, selected.as_ref());
            }
        }
        known && assigned
    }
}
