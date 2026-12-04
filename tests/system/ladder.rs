use crate::support::fixtures::repo_root;
use crate::support::for_each_parallel;
use plumb::check::{MemoryStore, check};
use plumb::domain::{AssumptionKind, ConflictKind, Disposition, Outcome, RefusalReason};
use plumb::evaluate::num::{q_from_str, q_int};
use plumb::runner::run_check;
use plumb::syntax::parser::{format, parse};
use plumb::syntax::span::SourceFile;
use std::fs;

#[test]
fn std_distance_ladder_checks_end_to_end() {
    let root = repo_root();

    let hubble = run_check(&root.join("examples/cosmology/hubble_tension.plumb"), None)
        .expect("examples/cosmology/hubble_tension.plumb must check cleanly");
    assert!(hubble.receipt.body.expectations.values().all(|&ok| ok));

    let conflict = &hubble.receipt.body.findings["planck_vs_shoes_h0"];
    assert!(
        matches!(
            conflict.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::CertifiedEnclosure,
                    ..
                }
            }
        ),
        "{conflict:?}"
    );
    assert_eq!(
        conflict.measures.get("conflict_core").map(String::as_str),
        Some("planck_2018_h0,shoes_2022_h0")
    );
    assert_eq!(
        conflict
            .measures
            .get("conflict_core.minimal")
            .map(String::as_str),
        Some("proved")
    );
    assert_eq!(
        conflict.measures.get("chi2_min.lo").map(String::as_str),
        Some("322624/13117")
    );
    assert!(
        conflict
            .assumptions
            .assumptions
            .contains_key("ontology.cold_dark_matter")
    );
    assert!(
        conflict
            .assumptions
            .assumptions
            .contains_key("ontology.standard_neutrinos_neff3046")
    );
    assert!(
        conflict
            .assumptions
            .assumptions
            .contains_key("calibration.shoes_2022_baseline")
    );
    assert!(
        conflict
            .assumptions
            .assumptions
            .contains_key("calibration.ngc4258_maser_disk"),
        "derived from lineage must carry geometric anchor assumptions into the Hubble comparison"
    );
    // The H0 comparison uses one bridge, `lcdm_h0`, for both records, and carries that bridge's grants
    // only: the BAO bridge it never evaluates does not leak its template regime onto the ledger.
    assert_eq!(
        conflict.bridge_id.as_deref(),
        Some("flat_lcdm_hubble_network.cosmo.hubble_constant")
    );
    assert!(
        !conflict
            .assumptions
            .assumptions
            .contains_key("regime.template_near_fiducial"),
        "an unused bridge's grant leaked: {:?}",
        conflict.assumptions
    );

    for key in ["q_dmap.lo", "q_dmap.hi"] {
        assert_eq!(conflict.measures[key], "322624/13117");
    }
    let honest = &hubble.receipt.body.findings["desi_shoes_rd_honest"];
    assert_eq!(honest.disposition.class_key(), "compared", "{honest:?}");
    assert_eq!(
        honest.bridge_id.as_deref(),
        Some(
            "flat_lcdm_hubble_network.lcdm_bao,flat_lcdm_hubble_network.cosmo.hubble_constant,flat_lcdm_hubble_network.cosmo.drag_horizon"
        )
    );
    assert!(
        honest
            .assumptions
            .assumptions
            .contains_key("regime.template_near_fiducial")
    );
    assert!(honest.measures.contains_key("witness.H0"));
    assert!(honest.measures.contains_key("witness.r_d"));
    assert!(honest.measures.contains_key("witness.Omega_m"));
    let chi2_hi = q_from_str(&honest.measures["chi2.hi"]).unwrap();
    assert!(
        chi2_hi < q_int(23),
        "official DESI DR2 ALL_GCcomb + SH0ES + Planck r_d witness must satisfy chi2 < 23, got {chi2_hi}"
    );

    let sne = run_check(
        &root.join("std/astronomy/supernovae/shoes_2022.plumb"),
        None,
    )
    .expect("std/astronomy/supernovae/shoes_2022.plumb must check cleanly");
    assert!(sne.receipt.body.expectations.values().all(|&ok| ok));

    // The IAU 2015 B2 parsec, 648000 / pi au, is the `pc` convention and the `1 pc` unit alike: it lies
    // strictly between the neighbouring whole metres and equals neither.
    let pc_check = check(
        &[SourceFile::new(
            "pc_check.plumb",
            "import std.core
claim pc_unit_exact : pc == 1 pc
  by exact_symbolic
claim pc_above : 30856775814913672 m < 1 pc
  by interval_enclosure
claim pc_below : 1 pc < 30856775814913673 m
  by interval_enclosure
claim pc_rounded : 1 pc == 30856775814913673 m
  by interval_enclosure
",
        )],
        &MemoryStore::default(),
    );
    assert!(
        pc_check.diagnostics.is_empty(),
        "{:?}",
        pc_check.diagnostics
    );
    for (claim, class) in [
        ("pc_unit_exact", "conditional_result"),
        ("pc_above", "conditional_result"),
        ("pc_below", "conditional_result"),
        ("pc_rounded", "conflict"),
    ] {
        assert_eq!(
            pc_check.findings[claim].disposition.class_key(),
            class,
            "{claim}: {:?}",
            pc_check.findings[claim].disposition
        );
    }
}

#[test]
fn cepheid_bias_pooling_vs_exact_cancellation_and_angular_parallax() {
    let src = r#"
import std.astronomy.ladder.cepheids

assumption calibration.synthetic_photometric_offset: CalibrationAndInstrument "Simulated shared magnitude zero-point."
assumption calibration.synthetic_metallicity_shift: CalibrationAndInstrument "Simulated shared abundance-related magnitude shift."
assumption stat.synthetic_cepheid_scatter: StatisticalModel "Simulated independent Gaussian magnitude errors."

nuisance zp_phot: mag ~ gaussian(sigma = 0.015 mag) assuming calibration.synthetic_photometric_offset, stat.synthetic_cepheid_scatter
bounded ceph_metal_sys: abs(delta) <= 0.020 mag assuming calibration.synthetic_metallicity_shift, stat.box_bound_modeling

role synth.wesenheit_lmc    : mag
role synth.wesenheit_host   : mag
role synth.delta_mu         : mag
role synth.cluster_parallax : mas "Parallax of a member star of one distant cluster."

measurement synth_lmc_w : synth.wesenheit_lmc {
  value    12.583 mag
  noise    gaussian(sigma = 0.012 mag) assuming stat.synthetic_cepheid_scatter
  shared   zp_phot along 1
  shared   ceph_metal_sys along 1
}

measurement synth_host_w : synth.wesenheit_host {
  value    25.016 mag
  noise    gaussian(sigma = 0.035 mag) assuming stat.synthetic_cepheid_scatter
  shared   zp_phot along 1
  shared   ceph_metal_sys along 1
}

measurement synth_delta_mu : synth.delta_mu {
  value    synth_host_w - synth_lmc_w
}

theory shifted_cepheid_model {
  mu_lmc  : mag
  mu_host : mag
  M_H_W   : mag
  predict synth.wesenheit_lmc = wesenheit_plz(mu_lmc, M_H_W, -3.299 mag, -0.217 mag, 10 d, 0)
  predict synth.wesenheit_host = wesenheit_plz(mu_host, M_H_W, -3.299 mag, -0.217 mag, 10 d, 0)
  predict synth.delta_mu = mu_host - mu_lmc
}

-- Common +0.018 mag shift on both sits inside |ceph_metal_sys| <= 0.020 mag -> systematics_limited.
compare joint_pooled : synth_lmc_w, synth_host_w ~ shifted_cepheid_model
  at     mu_lmc = 18.459 mag, mu_host = 30.892 mag, M_H_W = -5.894 mag
  accept chi2 <= 1/2
  by consistency_graph

-- Differential transfer cancels BOTH zp_phot and ceph_metal_sys to exact zero while retaining their assumptions.
compare diff_cancelled : synth_delta_mu ~ shifted_cepheid_model.synth.delta_mu
  at     mu_lmc = 18.459 mag, mu_host = 30.892 mag, M_H_W = -5.894 mag
  accept chi2 <= 1/1000
  by bounded_gaussian

-- Overdetermined angular-space parallax check (3 stars -> 1 shared cluster modulus), including a negative noisy parallax.
measurement cluster_star_1 : synth.cluster_parallax {
  value    0.012 mas
  noise    gaussian(sigma = 0.015 mas) assuming stat.gaussian_geometric
  shared   gaia_edr3_zp along 1
}

measurement cluster_star_2 : synth.cluster_parallax {
  value    -0.005 mas
  noise    gaussian(sigma = 0.015 mas) assuming stat.gaussian_geometric
  shared   gaia_edr3_zp along 1
}

measurement cluster_star_3 : synth.cluster_parallax {
  value    0.018 mas
  noise    gaussian(sigma = 0.015 mas) assuming stat.gaussian_geometric
  shared   gaia_edr3_zp along 1
}

theory distant_cluster {
  mu : mag
  -- One bridge serves all three stars: they record the same role.
  predict synth.cluster_parallax = parallax_from_mu(mu)
}

compare negative_parallax_angular_fit : cluster_star_1, cluster_star_2, cluster_star_3 ~ distant_cluster
  at     mu in [18 mag, 22 mag]
  accept chi2 <= 4
  by consistency_graph
"#;
    let report = check(
        &[SourceFile::new("cepheid_bias_check.plumb", src)],
        &MemoryStore::default(),
    );
    assert!(
        report.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        report.diagnostics
    );

    let joint = &report.findings["joint_pooled"];
    assert_eq!(
        joint.disposition.class_key(),
        "systematics_limited",
        "joint fit with common shift inside ceph_metal_sys must be systematics_limited: {joint:?}"
    );
    let diff = &report.findings["diff_cancelled"];
    assert_eq!(diff.disposition.class_key(), "compared", "{diff:?}");
    assert_eq!(diff.measures.get("chi2").map(String::as_str), Some("0"));
    assert_eq!(
        diff.assumptions
            .assumptions
            .values()
            .filter(|a| a.kind == AssumptionKind::PhysicalOntology)
            .count(),
        0
    );
    assert!(
        diff.assumptions
            .assumptions
            .contains_key("calibration.synthetic_photometric_offset"),
        "cancelled zp_phot assumption must stay in the ledger"
    );
    assert!(
        diff.assumptions
            .assumptions
            .contains_key("calibration.synthetic_metallicity_shift"),
        "cancelled ceph_metal_sys assumption must stay in the ledger"
    );

    let neg_plx = &report.findings["negative_parallax_angular_fit"];
    assert_eq!(neg_plx.disposition.class_key(), "compared", "{neg_plx:?}");
}

#[test]
fn double_counting_shoes_and_upstream_anchor_is_refused() {
    let src = r#"
import std.astronomy.supernovae.shoes_2022 (shoes_2022_h0, calibration.shoes_2022_baseline, calibration.sn_standardization, regime.low_z_cosmography)
import std.cosmology.flrw (cosmo.hubble_constant)
import std.astronomy.ladder.parallax (ngc4258_maser, astro.distance_megamaser)

theory double_count_model {
  H0   : km/s/Mpc
  d_ng : Mpc
  assume calibration.shoes_2022_baseline, calibration.sn_standardization, regime.low_z_cosmography
  predict cosmo.hubble_constant = H0
  predict astro.distance_megamaser = d_ng
}

compare double_counted : shoes_2022_h0, ngc4258_maser ~ double_count_model
  at     H0 in [60 km/s/Mpc, 80 km/s/Mpc], d_ng in [7 Mpc, 8 Mpc]
  accept chi2 <= 16
  by consistency_graph
"#;
    let report = check(
        &[SourceFile::new("double_count.plumb", src)],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let finding = &report.findings["double_counted"];
    assert!(
        matches!(
            finding.disposition,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                ..
            }
        ),
        "shoes_2022_h0 is derived from ngc4258_maser so combining both as independent must be refused: {finding:?}"
    );
}

#[test]
fn jla_and_r22_calibrator_share_sn1999dq() {
    let entry = tempfile::NamedTempFile::with_suffix(".plumb").unwrap();
    fs::write(
        entry.path(),
        r#"
import std.astronomy.supernovae.jla
import std.astronomy.supernovae.shoes_2022

theory calibrated_sn {
  predict sn.host_mass_step = -0.070 mag
    assuming regime.flat_lcdm_background, calibration.jla_standardization, stat.jla_host_step
  predict sn.m_b_pantheon_plus = -19.2518073718 mag
    assuming calibration.shoes_2022_baseline, calibration.sn_standardization
}

compare reused_calibrator: jla_2014_host_mass_step, shoes_2022_calibrator_mb ~ calibrated_sn
  expect blocked unknown_dataset_dependence
  by gaussian_ldlt
"#,
    )
    .unwrap();
    let report = run_check(entry.path(), None).unwrap().report;
    let finding = &report.findings["reused_calibrator"];
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                detail,
                ..
            } if detail.contains("benchmark.sn1999dq_event")
        ),
        "{finding:?}"
    );
}

#[test]
fn deliberate_circular_calibration_on_ladder_is_refused() {
    let src = r#"
import std.astronomy.supernovae.shoes_2022 (shoes_2022_h0, calibration.shoes_2022_baseline, calibration.sn_standardization, regime.low_z_cosmography)
import std.cosmology.flrw (cosmo.hubble_constant)

theory circular_h0 {
  scale : Dimensionless
  assume calibration.shoes_2022_baseline, calibration.sn_standardization, regime.low_z_cosmography
  predict cosmo.hubble_constant = scale * shoes_2022_h0
}

compare circular_check : shoes_2022_h0 ~ circular_h0
  at     scale in [1/2, 2]
  accept chi2 <= 4
  by consistency_graph
"#;
    let report = check(
        &[SourceFile::new("circular_ladder.plumb", src)],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let finding = &report.findings["circular_check"];
    assert!(
        matches!(
            finding.disposition,
            Disposition::Blocked {
                reason: RefusalReason::CircularCalibration,
                ..
            }
        ),
        "{finding:?}"
    );
}

#[test]
fn constructed_three_way_indirect_h0_conflict_isolates_exact_mus() {
    let src = r#"
import std.astronomy.ladder.parallax

assumption calibration.local_h0_synth : CalibrationAndInstrument "Synthetic tight local H0 calibration."
assumption ontology.early_rd_synth    : PhysicalOntology "Synthetic tight early-universe drag horizon."
assumption regime.bao_hrd_synth       : RegimeApproximation "Synthetic tight BAO H0*r_d product."

role synth.h0  : km/s/Mpc
role synth.rd  : Mpc
role synth.hrd : km/s

measurement local_h0 : synth.h0 {
  value    73 km/s/Mpc
  noise    gaussian(sigma = 0.5 km/s/Mpc) assuming stat.gaussian_geometric
  assuming calibration.local_h0_synth
}

inference early_rd : synth.rd {
  value          147 Mpc
  noise          gaussian(sigma = 0.5 Mpc) assuming stat.gaussian_geometric
  conditioned on early_recomb requires ontology.early_rd_synth
}

inference bao_hrd : synth.hrd {
  value          10100 km/s
  noise          gaussian(sigma = 50 km/s) assuming stat.gaussian_geometric
  conditioned on bao_product requires regime.bao_hrd_synth
}

theory indirect_triangle {
  H0   : km/s/Mpc
  r_d  : Mpc
  d_ng : Mpc
  assume ontology.early_rd_synth, regime.bao_hrd_synth
  predict synth.h0 = H0
  predict synth.rd = r_d
  predict synth.hrd = H0 * r_d
  predict astro.distance_megamaser = d_ng
}

-- Every pair of {local_h0, early_rd, bao_hrd} is consistent (chi2 = 0),
-- ngc4258_maser is an unrelated consistent geometric anchor,
-- and the three-way triangle conflicts because 73 * 147 = 10731 vs 10100 km/s.
compare triangle_mus : local_h0, early_rd, bao_hrd, ngc4258_maser ~ indirect_triangle
  at     H0 in [60 km/s/Mpc, 80 km/s/Mpc], r_d in [130 Mpc, 160 Mpc], d_ng in [7 Mpc, 8 Mpc]
  accept chi2 <= 16
  by consistency_graph
"#;
    let report = check(
        &[SourceFile::new("indirect_h0_mus.plumb", src)],
        &MemoryStore::default(),
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let finding = &report.findings["triangle_mus"];
    assert!(
        matches!(
            finding.disposition,
            Disposition::Evaluated {
                outcome: Outcome::Conflict {
                    kind: ConflictKind::CertifiedEnclosure,
                    ..
                }
            }
        ),
        "{finding:?}"
    );
    assert_eq!(
        finding.measures.get("conflict_core").map(String::as_str),
        Some("bao_hrd,early_rd,local_h0"),
        "MUS must isolate the exact 3-way conflict and exclude consistent ngc4258_maser: {:?}",
        finding.measures
    );
    assert_eq!(
        finding
            .measures
            .get("conflict_core.size")
            .map(String::as_str),
        Some("3")
    );
    assert_eq!(
        finding
            .measures
            .get("conflict_core.minimal")
            .map(String::as_str),
        Some("proved")
    );
    let core_assumptions = finding
        .measures
        .get("conflict_core.assumptions")
        .expect("core assumptions must be recorded");
    assert!(core_assumptions.contains("calibration.local_h0_synth"));
    assert!(core_assumptions.contains("ontology.early_rd_synth"));
    assert!(core_assumptions.contains("regime.bao_hrd_synth"));
    assert!(
        !core_assumptions.contains("calibration.ngc4258_maser_disk"),
        "excluded consistent anchor assumption must not pollute core assumptions: {core_assumptions}"
    );
}

#[test]
fn std_distance_ladder_formats_idempotently() {
    let root = repo_root();
    for rel in [
        "std/astronomy/ladder/parallax.plumb",
        "std/astronomy/ladder/cepheids.plumb",
        "std/astronomy/supernovae/shoes_2022.plumb",
        "std/cosmology/recombination.plumb",
        "std/cosmology/lss/desi_dr2_bao.plumb",
        "examples/cosmology/hubble_tension.plumb",
    ] {
        let text = fs::read_to_string(root.join(rel)).unwrap();
        let src = SourceFile::new(rel, &text);
        let parsed = parse(&src);
        assert!(
            parsed.diagnostics.is_empty(),
            "{rel}: {:?}",
            parsed.diagnostics
        );
        let first = format(&parsed.module, &src);
        let reparsed = parse(&SourceFile::new(rel, &first));
        assert!(
            reparsed.diagnostics.is_empty(),
            "{rel} after fmt: {:?}",
            reparsed.diagnostics
        );
        let second = format(&reparsed.module, &SourceFile::new(rel, &first));
        assert_eq!(first, second, "{rel} formatter must be idempotent");
    }
}

#[test]
fn hubble_observational_controls() {
    let root = repo_root().join("tests/system/hubble");
    let mut paths: Vec<_> = fs::read_dir(root)
        .unwrap()
        .map(|entry| entry.unwrap().path())
        .collect();
    paths.sort();
    for_each_parallel(&paths, |path| {
        let run = run_check(path, None).unwrap_or_else(|error| panic!("{path:?}: {error:?}"));
        if path.file_stem().is_some_and(|stem| stem == "same_host") {
            let findings = &run.receipt.body.findings;
            let contrast = &findings["zero_offset"].measures;
            let inflated_geometry = &findings["geometry_sensitivity"].measures;
            let exact = q_from_str(&inflated_geometry["chi2"]).unwrap();
            let lower = q_from_str(&contrast["chi2.lo"]).unwrap();
            let upper = q_from_str(&contrast["chi2.hi"]).unwrap();
            assert!(lower <= exact && exact <= upper);
            assert!(upper - lower <= q_from_str("1e-18").unwrap());
        }
        if path
            .file_stem()
            .is_some_and(|stem| stem == "pantheon_calibration")
        {
            // Direct 21-row solve at the fixture point. Omitting the cross-block gives 58.33705.
            for (finding, reference) in [
                ("distant_calibration", "57.00385566204"),
                ("shared_point", "32.83385599920"),
                ("hoyt_shared_point", "36.76085027065"),
            ] {
                let measures = &run.receipt.body.findings[finding].measures;
                let reference = q_from_str(reference).unwrap();
                let lo = q_from_str(&measures["chi2.lo"]).unwrap();
                let hi = q_from_str(&measures["chi2.hi"]).unwrap();
                assert!(lo <= reference && reference <= hi, "{finding}: {lo}..{hi}");
                assert!(hi - lo < q_from_str("0.000001").unwrap());
            }
        }
        assert!(!run.receipt.body.expectations.is_empty());
        for (name, passed) in &run.receipt.body.expectations {
            assert!(
                passed,
                "{path:?} {name}: {:?}",
                run.receipt.body.findings[name]
            );
        }
    });
}

#[test]
fn valcin_2026_dispersion_is_recorded_in_the_age_finding() {
    let source = SourceFile::new(
        "age_dispersion.plumb",
        r#"
import std.cosmology.age

theory cluster_clock {
  predict age.globular_cluster = 13.61 Gyr assuming calibration.cluster_clock
}

compare age_2026: valcin_2026_gc_age ~ cluster_clock
  accept chi2 <= 1
  by bounded_gaussian
"#,
    );
    let report = check(&[source], &MemoryStore::default());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    let finding = &report.findings["age_2026"];
    assert_eq!(finding.disposition.class_key(), "compared");
    let id = "stat.valcin_2026_intrinsic_dispersion";
    let premise = &finding.assumptions.assumptions[id];
    assert_eq!(premise.kind, AssumptionKind::StatisticalModel);
    assert!(premise.statement.contains("intrinsic dispersion"));
}

#[test]
fn installed_hubble_scope_reports_all_primary_blocks() {
    let directory = tempfile::tempdir().unwrap();
    let candidate = directory.path().join("candidate.plumb");
    fs::write(
        &candidate,
        include_str!("../../examples/cosmology/expansion_audit.plumb"),
    )
    .unwrap();
    let scope = "std.cosmology.expansion";
    let run =
        plumb::runner::run_audit(&candidate, None, None, "baseline_lcdm", scope, None).unwrap();
    for name in [
        "ladder",
        "sn_shape",
        "bao",
        "early",
        "deuterium",
        "helium",
        "clocks",
        "age",
        "global_joint",
    ] {
        assert!(
            run.report
                .findings
                .contains_key(&format!("{scope}::{name}"))
        );
    }
    let joint = &run.report.findings[&format!("{scope}::global_joint")];
    assert_eq!(joint.disposition.class_key(), "conflict");
    assert_eq!(
        joint.measures["conflict_core"],
        "pantheon_plus_calibrator_mb,pantheon_plus_disjoint_sn,planck_pr4_camspec_compressed"
    );
    assert_eq!(joint.measures["conflict_core.minimal"], "proved");
    assert_eq!(joint.measures["conflict_cores.complete"], "true");
    assert_eq!(
        joint.measures["conditional.observed"],
        "pantheon_plus_disjoint_sn"
    );
}
