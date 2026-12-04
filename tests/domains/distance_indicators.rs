use plumb::check::Report;
use plumb::domain::{Disposition, RefusalReason, parse_json_strict};
use plumb::runner::run_check_with_std;
use plumb::syntax::ir::TableArtifact;
use sha2::{Digest, Sha256};
use std::fmt::Write;
use std::path::Path;

fn check_example(name: &str) -> Report {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("examples/astronomy")
        .join(format!("{name}.plumb"));
    let report = run_check_with_std(&path, None, None).unwrap().report;
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(!report.expectations.is_empty());
    for (name, passed) in &report.expectations {
        assert!(*passed, "{name}: {:?}", report.findings[name]);
    }
    report
}

fn source_rows(raw: &str, columns: &[&str], count: usize, expected_digest: &str) -> TableArtifact {
    let table: TableArtifact = parse_json_strict(raw.as_bytes(), "source table").unwrap();
    assert_eq!(table.columns, columns);
    assert_eq!(table.rows.len(), count);
    let mut canonical = String::new();
    for row in &table.rows {
        assert_eq!(row.values.len(), columns.len());
        canonical.push_str(&row.label);
        for col in columns {
            write!(canonical, " {}", row.values[*col]).unwrap();
        }
        canonical.push('\n');
    }
    assert_eq!(
        format!("{:x}", Sha256::digest(canonical)),
        expected_digest,
        "{} differs from the source row order or numeric cells",
        table.id
    );
    table
}

#[test]
fn type_ii_plateau_catalogue_and_distance_bridges() {
    // Canonical decimal transcription of the three projections of Table 1.
    source_rows(
        include_str!("../../std/data/sn_type_ii_hamuy_pinto_plateau.table.json"),
        &[
            "A_gal_V",
            "A_host_V",
            "V",
            "sigma_V",
            "v_FeII",
            "sigma_v_FeII",
        ],
        17,
        "7556f9aab43827d6de83453eed27661c4b49020798ba5a1148487a42894b62bf",
    );
    source_rows(
        include_str!("../../std/data/sn_type_ii_hamuy_pinto_cmb.table.json"),
        &["cz_CMB"],
        16,
        "0a45418a232fbb9d7b0bfbcc66b811b0d06911330b45cb8874fcbab2a3af2ad4",
    );
    source_rows(
        include_str!("../../std/data/sn_type_ii_hamuy_pinto_i_band.table.json"),
        &["I", "sigma_I"],
        15,
        "3fc63340b4bf4f8266a3330d9fb1e73b6925cf1c7bb8600f10604538b01a8034",
    );

    let report = check_example("sn_type_ii");
    assert_eq!(report.findings["epm_agrees"].measures["chi2"], "0");
    assert_eq!(
        report.findings["epm_wrong_dilution"].measures["chi2"],
        "100"
    );
    assert!(matches!(
        &report.findings["scm_needs_hbeta"].disposition,
        Disposition::Blocked {
            reason: RefusalReason::IncompatibleConditioning,
            blocked_by: Some(premise),
            ..
        } if premise == "calibration.type_ii_scm_velocity"
    ));
}
