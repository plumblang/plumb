use super::{Families, Inputs, Study, Symbols};
use plumb_domain::Finding;
use plumb_evaluate::compare::forecast::design::Design;
use serde::Serialize;
use std::collections::BTreeSet;

#[derive(Serialize)]
pub struct SampleReview {
    pub status: &'static str,
    pub development_datasets: Families,
    pub shared_datasets: Families,
    pub shared_releases: BTreeSet<String>,
    pub possible_shared_objects: BTreeSet<String>,
    #[serde(skip_serializing_if = "BTreeSet::is_empty")]
    pub unverified_object_catalogues: BTreeSet<String>,
    pub unreviewed: BTreeSet<String>,
    pub observations: BTreeSet<String>,
}

impl Study {
    pub fn sample_review<'a>(
        &self,
        design: &Design,
        findings: impl Iterator<Item = &'a Finding>,
        prediction_inputs: impl Iterator<Item = &'a String>,
    ) -> SampleReview {
        let mut inputs = Inputs::default();
        let mut development_datasets: Families = self
            .fits
            .values()
            .flat_map(|f| f.datasets.iter().cloned())
            .collect();
        let mut unreviewed = BTreeSet::new();
        let mut observations = BTreeSet::new();
        let mut shared_releases = BTreeSet::new();
        let mut possible_shared_objects = BTreeSet::new();
        let mut unverified_object_catalogues = BTreeSet::new();
        let labels = design
            .rows
            .iter()
            .map(|r| &r.label)
            .collect::<BTreeSet<_>>();
        for obs in findings.flat_map(|f| &f.observed) {
            observations.insert(obs.symbol.clone());
            if !inputs.identify(self, Symbols::Workspace, obs, &mut development_datasets) {
                unreviewed.insert(obs.symbol.clone());
            }
            // A difference binds row labels to roles. They cannot rule out a reused object.
            for (release, rows) in &obs.lineage.releases {
                if *release == design.release
                    && (design.minus.is_some()
                        || rows
                            .as_ref()
                            .is_none_or(|ids| ids.iter().any(|id| labels.contains(id))))
                {
                    shared_releases.insert(release.clone());
                }
            }
            if design.minus.is_some() {
                unverified_object_catalogues.extend(obs.lineage.objects.keys().cloned());
            }
            for objects in obs.lineage.objects.values().flatten() {
                possible_shared_objects
                    .extend(objects.iter().filter(|id| labels.contains(*id)).cloned());
            }
        }
        for name in prediction_inputs {
            if let Some(ids) = self.identities.get(name) {
                development_datasets.extend(ids.iter().cloned());
            } else {
                unreviewed.insert(name.clone());
            }
        }
        let shared_datasets: Families = development_datasets
            .intersection(&design.datasets)
            .cloned()
            .collect();
        let status = if !shared_datasets.is_empty() || !shared_releases.is_empty() {
            "reused"
        } else if !unreviewed.is_empty()
            || observations.is_empty()
            || !unverified_object_catalogues.is_empty()
            || !possible_shared_objects.is_empty()
        {
            "unknown"
        } else {
            "no_declared_overlap"
        };
        SampleReview {
            status,
            development_datasets,
            shared_datasets,
            shared_releases,
            possible_shared_objects,
            unverified_object_catalogues,
            unreviewed,
            observations,
        }
    }
}
