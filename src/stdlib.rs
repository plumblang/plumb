use crate::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

pub const EMBEDDED_STD_LOCK: &str = include_str!("../std/lock.json");
pub const STD_FILE_ID_BASE: u32 = 0x8000_0000;
pub(crate) const STD_ARTIFACT_PREFIX: &str = "std::";
pub(crate) const STD_ARTIFACT_SEAL: &str = "std::/sealed";

pub(crate) fn is_std_module(name: &str) -> bool {
    name == "std" || name.starts_with("std.")
}

pub(crate) fn is_std_source_path(path: &str) -> bool {
    let normalized = path.replace('\\', "/");
    normalized
        .strip_prefix("std/")
        .and_then(|rest| rest.strip_suffix(".plumb"))
        .is_some_and(|stem| !stem.is_empty())
}

/// Built-in standard library `.plumb` modules embedded at compile time for pure `check()` callers.
/// Entries are ordered by canonical dotted module path; `plumb validate` verifies exact-byte parity
/// against on-disk `std/` and `std/lock.json`.
pub const EMBEDDED_STD: &[(&str, &str, &str)] = &[
    (
        "std.acoustics.gas_thermometry",
        "std/acoustics/gas_thermometry.plumb",
        include_str!("../std/acoustics/gas_thermometry.plumb"),
    ),
    (
        "std.astronomy.bolometry",
        "std/astronomy/bolometry.plumb",
        include_str!("../std/astronomy/bolometry.plumb"),
    ),
    (
        "std.astronomy.cepheids",
        "std/astronomy/cepheids.plumb",
        include_str!("../std/astronomy/cepheids.plumb"),
    ),
    (
        "std.astronomy.parallax",
        "std/astronomy/parallax.plumb",
        include_str!("../std/astronomy/parallax.plumb"),
    ),
    (
        "std.astronomy.sne_ia",
        "std/astronomy/sne_ia.plumb",
        include_str!("../std/astronomy/sne_ia.plumb"),
    ),
    (
        "std.atomic",
        "std/atomic.plumb",
        include_str!("../std/atomic.plumb"),
    ),
    (
        "std.atomic.spectroscopy",
        "std/atomic/spectroscopy.plumb",
        include_str!("../std/atomic/spectroscopy.plumb"),
    ),
    (
        "std.core",
        "std/core.plumb",
        include_str!("../std/core.plumb"),
    ),
    (
        "std.cosmology",
        "std/cosmology.plumb",
        include_str!("../std/cosmology.plumb"),
    ),
    (
        "std.cosmology.bbn",
        "std/cosmology/bbn.plumb",
        include_str!("../std/cosmology/bbn.plumb"),
    ),
    (
        "std.cosmology.cmb_bao",
        "std/cosmology/cmb_bao.plumb",
        include_str!("../std/cosmology/cmb_bao.plumb"),
    ),
    (
        "std.cosmology.helium_response",
        "std/cosmology/helium_response.plumb",
        include_str!("../std/cosmology/helium_response.plumb"),
    ),
    (
        "std.cosmology.hubble_ladder",
        "std/cosmology/hubble_ladder.plumb",
        include_str!("../std/cosmology/hubble_ladder.plumb"),
    ),
    (
        "std.cosmology.recombination",
        "std/cosmology/recombination.plumb",
        include_str!("../std/cosmology/recombination.plumb"),
    ),
    (
        "std.cosmology.structure_growth",
        "std/cosmology/structure_growth.plumb",
        include_str!("../std/cosmology/structure_growth.plumb"),
    ),
    (
        "std.cosmology.temperature_scaling",
        "std/cosmology/temperature_scaling.plumb",
        include_str!("../std/cosmology/temperature_scaling.plumb"),
    ),
    (
        "std.gauge",
        "std/gauge.plumb",
        include_str!("../std/gauge.plumb"),
    ),
    (
        "std.geophysics.normal_gravity",
        "std/geophysics/normal_gravity.plumb",
        include_str!("../std/geophysics/normal_gravity.plumb"),
    ),
    (
        "std.geophysics.seismic_elasticity",
        "std/geophysics/seismic_elasticity.plumb",
        include_str!("../std/geophysics/seismic_elasticity.plumb"),
    ),
    (
        "std.gravity",
        "std/gravity.plumb",
        include_str!("../std/gravity.plumb"),
    ),
    (
        "std.gravity.roles",
        "std/gravity/roles.plumb",
        include_str!("../std/gravity/roles.plumb"),
    ),
    (
        "std.gravity.weak_field",
        "std/gravity/weak_field.plumb",
        include_str!("../std/gravity/weak_field.plumb"),
    ),
    (
        "std.kinematics",
        "std/kinematics.plumb",
        include_str!("../std/kinematics.plumb"),
    ),
    (
        "std.leptons",
        "std/leptons.plumb",
        include_str!("../std/leptons.plumb"),
    ),
    (
        "std.materials",
        "std/materials.plumb",
        include_str!("../std/materials.plumb"),
    ),
    (
        "std.materials.thermal_response",
        "std/materials/thermal_response.plumb",
        include_str!("../std/materials/thermal_response.plumb"),
    ),
    (
        "std.math.correlated_estimates",
        "std/math/correlated_estimates.plumb",
        include_str!("../std/math/correlated_estimates.plumb"),
    ),
    (
        "std.math.rational",
        "std/math/rational.plumb",
        include_str!("../std/math/rational.plumb"),
    ),
    (
        "std.metrology.electrical",
        "std/metrology/electrical.plumb",
        include_str!("../std/metrology/electrical.plumb"),
    ),
    (
        "std.optics.fresnel",
        "std/optics/fresnel.plumb",
        include_str!("../std/optics/fresnel.plumb"),
    ),
    (
        "std.optics.fused_silica",
        "std/optics/fused_silica.plumb",
        include_str!("../std/optics/fused_silica.plumb"),
    ),
    (
        "std.orbital",
        "std/orbital.plumb",
        include_str!("../std/orbital.plumb"),
    ),
    (
        "std.orbital.binary_motion",
        "std/orbital/binary_motion.plumb",
        include_str!("../std/orbital/binary_motion.plumb"),
    ),
    (
        "std.particle.lepton_universality",
        "std/particle/lepton_universality.plumb",
        include_str!("../std/particle/lepton_universality.plumb"),
    ),
    (
        "std.particle.neutrino_trident",
        "std/particle/neutrino_trident.plumb",
        include_str!("../std/particle/neutrino_trident.plumb"),
    ),
    (
        "std.photometry",
        "std/photometry.plumb",
        include_str!("../std/photometry.plumb"),
    ),
    (
        "std.quantum",
        "std/quantum.plumb",
        include_str!("../std/quantum.plumb"),
    ),
    (
        "std.quantum.bell_trials",
        "std/quantum/bell_trials.plumb",
        include_str!("../std/quantum/bell_trials.plumb"),
    ),
    (
        "std.relativity",
        "std/relativity.plumb",
        include_str!("../std/relativity.plumb"),
    ),
    (
        "std.soft_matter.brownian_diffusion",
        "std/soft_matter/brownian_diffusion.plumb",
        include_str!("../std/soft_matter/brownian_diffusion.plumb"),
    ),
    (
        "std.soft_matter.capillarity",
        "std/soft_matter/capillarity.plumb",
        include_str!("../std/soft_matter/capillarity.plumb"),
    ),
    (
        "std.statistics",
        "std/statistics.plumb",
        include_str!("../std/statistics.plumb"),
    ),
    (
        "std.thermo",
        "std/thermo.plumb",
        include_str!("../std/thermo.plumb"),
    ),
];

pub const EMBEDDED_STD_ARTIFACTS: &[(&str, &str)] = &[
    (
        "data/desi_dr2_bao.axes.json",
        include_str!("../std/data/desi_dr2_bao.axes.json"),
    ),
    (
        "data/desi_dr2_bao.cov.json",
        include_str!("../std/data/desi_dr2_bao.cov.json"),
    ),
    (
        "data/desi_dr2_bao.table.json",
        include_str!("../std/data/desi_dr2_bao.table.json"),
    ),
    (
        "data/eboss_lrg_dr16.axes.json",
        include_str!("../std/data/eboss_lrg_dr16.axes.json"),
    ),
    (
        "data/eboss_lrg_dr16.cov.json",
        include_str!("../std/data/eboss_lrg_dr16.cov.json"),
    ),
    (
        "data/eboss_lrg_dr16.table.json",
        include_str!("../std/data/eboss_lrg_dr16.table.json"),
    ),
    (
        "math/proofs/equal_half_weights.lean",
        include_str!("../std/math/proofs/equal_half_weights.lean"),
    ),
];

pub fn std_artifacts() -> BTreeMap<String, Vec<u8>> {
    EMBEDDED_STD_ARTIFACTS
        .iter()
        .map(|(path, text)| (path.to_string(), text.as_bytes().to_vec()))
        .collect()
}

pub fn std_modules() -> BTreeMap<String, SourceFile> {
    let mut out = BTreeMap::new();
    for (idx, (module_name, rel_path, text)) in EMBEDDED_STD.iter().enumerate() {
        out.insert(
            (*module_name).to_string(),
            SourceFile::with_id(
                FileId(STD_FILE_ID_BASE + idx as u32),
                (*rel_path).to_string(),
                (*text).to_string(),
            ),
        );
    }
    out
}
