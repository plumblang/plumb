use crate::syntax::span::{FileId, SourceFile};
use std::collections::BTreeMap;

pub const STD_FILE_ID_BASE: u32 = 0x8000_0000;

/// Built-in standard library `.plumb` modules embedded at compile time for pure `check()` callers.
/// Entries are ordered by canonical dotted module path; `plumb validate` verifies exact-byte parity
/// against on-disk `std/` and `std/lock.json`.
pub const EMBEDDED_STD: &[(&str, &str, &str)] = &[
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
        "std.cosmology.cmb_bao",
        "std/cosmology/cmb_bao.plumb",
        include_str!("../std/cosmology/cmb_bao.plumb"),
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
        "std.fields",
        "std/fields.plumb",
        include_str!("../std/fields.plumb"),
    ),
    (
        "std.gauge",
        "std/gauge.plumb",
        include_str!("../std/gauge.plumb"),
    ),
    (
        "std.gravity",
        "std/gravity.plumb",
        include_str!("../std/gravity.plumb"),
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
        "std.relativity",
        "std/relativity.plumb",
        include_str!("../std/relativity.plumb"),
    ),
    (
        "std.statistics",
        "std/statistics.plumb",
        include_str!("../std/statistics.plumb"),
    ),
];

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
