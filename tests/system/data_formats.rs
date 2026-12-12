use crate::support::fixtures::sha256_hex;
use plumb::check::{MemoryStore, Report, check, check_with_modules_and_memo};
use plumb::domain::{Disposition, Outcome, RefusalReason};
use plumb::evaluate::linalg::{CertificateMemo, SpdCertificate, SpdKey};
use plumb::runner::{RunOptions, default_std_root, lock_dir, run_check};
use plumb::syntax::diag::Code;
use plumb::syntax::parser::{dump, format, parse};
use plumb::syntax::resolve::std_modules;
use plumb::syntax::span::SourceFile;
use serde_json::json;
use std::{collections::BTreeMap, fs, sync::Arc};

pub(crate) const SOURCE: &str = r#"
role sample.flux: Dimensionless
catalogue sky: "Stable object IDs"
release observing_run: "Two calibrated observations" objects sky
artifact ax: Axes from "axes.json" rows 2 release observing_run
artifact optical: FITS[Dimensionless] from "observations.fits" hdu "PHOTOMETRY" axes ax rows 2 labels "id" objects "object"
artifact noise_model: FITS hdu 3 from "observations.fits" axes ax, ax rows 2
artifact infrared: CSV[Dimensionless] from "flux.csv" axes ax rows 2 labels "row,id" objects "object"
measurement seen_fits: Vector[ax, Dimensionless] {
  value optical["flux"]
  noise gaussian(cov = noise_model)
}
measurement seen_csv: Vector[ax, Dimensionless] {
  value infrared["flux"]
  noise gaussian(cov = noise_model)
}
theory zero {
  predict sample.flux = 0
}
compare fits_agreement: seen_fits ~ zero accept chi2 <= 5 by gaussian_ldlt
compare csv_agreement: seen_csv ~ zero accept chi2 <= 5 by gaussian_ldlt
claim equal_checksums: sum(row in optical, row["flux"]) == sum(other in infrared, other["flux"])
  expect conditional_result
  by exact_rational
"#;

pub(crate) const CSV: &str = r#""row,id",object,"flux"
"north, a","object ""A""","1"
south,object B,"2"
"#;

// Generated independently with Python gzip.compress from two rows of binary64 covariance.
pub(crate) const GZIP1: [&[u8]; 2] = [
    &[
        31, 139, 8, 0, 0, 0, 0, 0, 2, 255, 115, 96, 128, 0, 251, 7, 16, 26, 0, 105, 90, 136, 157,
        16, 0, 0, 0,
    ],
    &[
        31, 139, 8, 0, 0, 0, 0, 0, 2, 255, 179, 127, 192, 0, 6, 246, 31, 32, 52, 0, 220, 167, 99,
        167, 16, 0, 0, 0,
    ],
];
const GZIP2: [&[u8]; 2] = [
    &[
        31, 139, 8, 0, 0, 0, 0, 0, 2, 255, 115, 176, 103, 120, 192, 128, 4, 0, 170, 32, 115, 244,
        16, 0, 0, 0,
    ],
    &[
        31, 139, 8, 0, 0, 0, 0, 0, 2, 255, 179, 183, 127, 240, 129, 1, 9, 0, 0, 152, 50, 86, 30,
        16, 0, 0, 0,
    ],
];

fn extend_hdu(bytes: &mut Vec<u8>, cards: &[&str], data: &[u8]) {
    for card in cards.iter().copied().chain(["END"]) {
        assert!(card.len() <= 80);
        bytes.extend(format!("{card:<80}").into_bytes());
    }
    bytes.resize(bytes.len().next_multiple_of(2880), b' ');
    bytes.extend_from_slice(data);
    bytes.resize(bytes.len().next_multiple_of(2880), 0);
}

pub(crate) fn empty_primary() -> Vec<u8> {
    let mut file = Vec::new();
    extend_hdu(
        &mut file,
        &["SIMPLE  = T", "BITPIX  = 8", "NAXIS   = 0", "EXTEND  = T"],
        &[],
    );
    file
}

pub(crate) fn extend_flux_table(
    file: &mut Vec<u8>,
    name: &str,
    flux: [f64; 2],
    second_label: &[u8; 9],
) {
    let mut table = Vec::new();
    for (label, object, value) in [
        (b"north, a ", b"object \"A\"", flux[0]),
        (second_label, b"object B  ", flux[1]),
    ] {
        table.extend_from_slice(label);
        table.extend_from_slice(object);
        table.extend(value.to_be_bytes());
    }
    extend_hdu(
        file,
        &[
            "XTENSION= 'BINTABLE'",
            "BITPIX  = 8",
            "NAXIS   = 2",
            "NAXIS1  = 27",
            "NAXIS2  = 2",
            "PCOUNT  = 0",
            "GCOUNT  = 1",
            &format!("EXTNAME = '{name}'"),
            "TFIELDS = 3",
            "TTYPE1  = 'id'",
            "TFORM1  = '9A'",
            "TTYPE2  = 'object'",
            "TFORM2  = '10A'",
            "TTYPE3  = 'flux'",
            "TFORM3  = '1D'",
        ],
        &table,
    );
}

pub(crate) fn extend_covariance(
    file: &mut Vec<u8>,
    name: &str,
    side: usize,
    algorithm: &str,
    tiles: &[&[u8]],
) {
    let mut descriptors = Vec::new();
    let mut heap = Vec::new();
    for tile in tiles {
        descriptors.extend((tile.len() as i64).to_be_bytes());
        descriptors.extend((heap.len() as i64).to_be_bytes());
        heap.extend_from_slice(tile);
    }
    let size = format!("PCOUNT  = {}", heap.len());
    descriptors.extend(heap);
    extend_hdu(
        file,
        &[
            "XTENSION= 'BINTABLE'",
            "BITPIX  = 8",
            "NAXIS   = 2",
            "NAXIS1  = 16",
            &format!("NAXIS2  = {}", tiles.len()),
            &size,
            "GCOUNT  = 1",
            &format!("EXTNAME = '{name}'"),
            "TFIELDS = 1",
            "TTYPE1  = 'COMPRESSED_DATA'",
            "TFORM1  = '1QB'",
            "ZIMAGE  = T",
            &format!("ZCMPTYPE= '{algorithm}'"),
            "ZBITPIX = -64",
            "ZNAXIS  = 2",
            &format!("ZNAXIS1 = {side}"),
            &format!("ZNAXIS2 = {side}"),
            &format!("ZTILE2  = {}", side.div_ceil(tiles.len())),
            "ZQUANTIZ= 'NONE'",
        ],
        &descriptors,
    );
}

fn fits(algorithm: &str, tiles: [&[u8]; 2], second_label: &[u8; 9]) -> Vec<u8> {
    let mut file = empty_primary();
    extend_flux_table(&mut file, "PHOTOMETRY", [1., 2.], second_label);
    extend_covariance(&mut file, "COVARIANCE", 2, algorithm, &tiles);
    file
}

pub(crate) fn axes() -> Vec<u8> {
    serde_json::to_vec(&json!({
        "schema_version": "plumb.axis_manifest/v1",
        "id": "observing_run_rows",
        "items": [
            {"id": "north, a", "role": "sample.flux", "unit": "Dimensionless", "coordinate": "0", "object": "object \"A\""},
            {"id": "south", "role": "sample.flux", "unit": "Dimensionless", "coordinate": "1", "object": "object B"},
        ]
    })).unwrap()
}

fn store(fits: &[u8], csv: &[u8], axes: &[u8]) -> MemoryStore {
    let mut store = MemoryStore::default();
    for (path, bytes) in [
        ("observations.fits", fits),
        ("flux.csv", csv),
        ("axes.json", axes),
    ] {
        store.insert_path(path, sha256_hex(bytes), bytes.to_vec());
    }
    store
}

fn pure_check(source: &str, fits: &[u8], csv: &[u8], axes: &[u8]) -> Report {
    check(
        &[SourceFile::new("example.plumb", source)],
        &store(fits, csv, axes),
    )
}

#[test]
fn fits_and_quoted_csv_pass_and_conflict_with_the_same_exact_covariance() {
    for (algorithm, tiles) in [("GZIP_1", GZIP1), ("GZIP_2", GZIP2)] {
        let fits = fits(algorithm, tiles, b"south    ");
        let axes = axes();
        let dir = tempfile::tempdir().unwrap();
        let file = dir.path().join("example.plumb");
        for (path, bytes) in [
            ("axes.json", &*axes),
            ("flux.csv", CSV.as_bytes()),
            ("observations.fits", &*fits),
        ] {
            fs::write(dir.path().join(path), bytes).unwrap();
        }
        let parsed = SourceFile::new("example.plumb", SOURCE);
        let formatted = format(&parse(&parsed).module, &parsed);
        let reparsed = parse(&SourceFile::new("example.plumb", &formatted));
        assert!(
            reparsed.diagnostics.is_empty(),
            "{:?}",
            reparsed.diagnostics
        );
        assert_eq!(dump(&parse(&parsed).module), dump(&reparsed.module));
        for (source, class) in [
            (formatted.clone(), "compared"),
            (formatted.replace("chi2 <= 5", "chi2 <= 3"), "conflict"),
        ] {
            let pure = pure_check(&source, &fits, CSV.as_bytes(), &axes);
            assert!(
                pure.diagnostics.is_empty(),
                "{algorithm}: {:#?}",
                pure.diagnostics
            );
            assert_eq!(
                pure.findings["equal_checksums"].disposition.class_key(),
                "conditional_result"
            );
            for name in ["fits_agreement", "csv_agreement"] {
                assert_eq!(pure.findings[name].measures["chi2"], "4");
                assert_eq!(pure.findings[name].disposition.class_key(), class);
            }
            fs::write(&file, source).unwrap();
            let (_, lock) = lock_dir(dir.path()).unwrap();
            assert_eq!(lock.artifacts.len(), 3);
            assert_eq!(
                lock.artifacts["observations.fits"].sha256,
                sha256_hex(&fits)
            );
            let loaded = run_check(
                &file,
                RunOptions {
                    std_root: default_std_root().as_deref(),
                    ..RunOptions::default()
                },
            )
            .unwrap()
            .report;
            assert_eq!(loaded.findings, pure.findings);
            assert_eq!(loaded.ir_sha256, pure.ir_sha256);
        }
        let by_name = formatted.replace("hdu 3", r#"hdu "COVARIANCE""#);
        let alternate = pure_check(&by_name, &fits, CSV.as_bytes(), &axes);
        let baseline = pure_check(&formatted, &fits, CSV.as_bytes(), &axes);
        assert_eq!(alternate.findings, baseline.findings);
        assert_ne!(alternate.ir_sha256, baseline.ir_sha256);
    }
}

// Elaboration takes the FITS decodings a store kept while validating a digest instead of decoding
// the bytes again, and decodes them itself for any other selection. Kept decodings stand for the
// verified bytes of a digest, so decodings of other bytes show that they are the ones read.
#[test]
fn elaboration_reads_the_fits_decodings_a_store_kept_for_a_digest() {
    use plumb::domain::data::fits::{Config, HduSelection, decode_with};
    let axes = axes();
    let served = fits("GZIP_1", GZIP1, b"south    ");
    let mut doubled = empty_primary();
    extend_flux_table(&mut doubled, "PHOTOMETRY", [2., 4.], b"south    ");
    extend_covariance(&mut doubled, "COVARIANCE", 2, "GZIP_1", &GZIP1);
    let photometry = Config {
        hdu: Some(HduSelection::Name("PHOTOMETRY".into())),
        labels: vec!["id".into()],
        objects: Some("object".into()),
    };
    let covariance = Config {
        hdu: Some(HduSelection::Index(3)),
        ..Config::default()
    };
    let keep = |store: &mut MemoryStore, bytes: &[u8], configs: &[&Config]| {
        store.keep_fits(
            &sha256_hex(&served),
            configs
                .iter()
                .map(|&cfg| (cfg.clone(), decode_with(bytes, cfg).unwrap())),
        );
    };
    let kept = |bytes: &[u8], configs: &[&Config], verified: bool| {
        let mut store = store(&served, CSV.as_bytes(), &axes);
        if verified {
            store.insert_hashed("observations.fits", served.clone());
        }
        keep(&mut store, bytes, configs);
        check(&[SourceFile::new("example.plumb", SOURCE)], &store)
    };
    let both = [&photometry, &covariance];
    let plain = pure_check(SOURCE, &served, CSV.as_bytes(), &axes);
    assert_eq!(plain.findings["fits_agreement"].measures["chi2"], "4");
    let same = kept(&served, &both, true);
    assert_eq!(same.findings, plain.findings);
    assert_eq!(same.ir_sha256, plain.ir_sha256);
    let replaced = kept(&doubled, &both, true);
    let finding = &replaced.findings["fits_agreement"];
    assert_eq!(finding.measures["chi2"], "16");
    assert_eq!(finding.disposition.class_key(), "conflict");
    let elsewhere = Config {
        hdu: Some(HduSelection::Index(2)),
        ..photometry.clone()
    };
    assert_eq!(kept(&doubled, &[&elsewhere], true).findings, plain.findings);
    // Bytes not yet verified against their digest keep no decodings.
    assert_eq!(kept(&doubled, &both, false).findings, plain.findings);
    // New bytes for a digest drop the decodings kept for the old ones.
    let mut store = store(&served, CSV.as_bytes(), &axes);
    store.insert_hashed("observations.fits", served.clone());
    keep(&mut store, &doubled, &both);
    store.insert(sha256_hex(&served), served.clone());
    let overwritten = check(&[SourceFile::new("example.plumb", SOURCE)], &store);
    assert_eq!(overwritten.findings, plain.findings);
}

#[test]
fn scaled_fits_and_csv_columns_read_the_printed_numbers_times_the_scale() {
    let fits = fits("GZIP_1", GZIP1, b"south    ");
    let axes = axes();
    let baseline = pure_check(SOURCE, &fits, CSV.as_bytes(), &axes);
    let scaled = SOURCE
        .replace("FITS[Dimensionless]", "FITS[1e-1 Dimensionless]")
        .replace("CSV[Dimensionless]", "CSV[1e-1 Dimensionless]")
        .replace("chi2 <= 5", "chi2 == 1/25");
    let report = pure_check(&scaled, &fits, CSV.as_bytes(), &axes);
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    assert_eq!(
        report.findings["equal_checksums"].disposition.class_key(),
        "conditional_result"
    );
    for name in ["fits_agreement", "csv_agreement"] {
        assert_eq!(report.findings[name].measures["chi2"], "1/25");
        assert_eq!(report.findings[name].disposition.class_key(), "compared");
    }
    assert_ne!(report.ir_sha256, baseline.ir_sha256);
}

#[test]
fn malformed_formats_are_refused_during_lock_and_elaboration() {
    let valid_fits = fits("GZIP_1", GZIP1, b"south    ");
    let axes = axes();
    let mut corrupt_gzip = GZIP1[0].to_vec();
    let crc = corrupt_gzip.len() - 8;
    corrupt_gzip[crc] ^= 1;
    let corrupt_fits = fits("GZIP_1", [&corrupt_gzip, GZIP1[1]], b"south    ");
    let duplicate_fits = fits("GZIP_1", GZIP1, b"north, a ");
    let duplicate_header = CSV.replace(r#""flux""#, "object");
    let duplicate_label = CSV.replace("south,", "\"north, a\",");
    let malformed_csv = CSV.replace(r#""2""#, "\"2");
    let duplicate_key = String::from_utf8(axes.clone()).unwrap().replacen(
        r#""id":"observing_run_rows""#,
        r#""id":"observing_run_rows","id":"duplicate""#,
        1,
    );
    for (fits, csv, axes, detail) in [
        (&*corrupt_fits, CSV, &*axes, "CRC32"),
        (
            &*duplicate_fits,
            CSV,
            &*axes,
            "FITS row 2: duplicate row label `north, a`",
        ),
        (
            &*valid_fits,
            &duplicate_header,
            &*axes,
            "duplicate table header",
        ),
        (
            &*valid_fits,
            &duplicate_label,
            &*axes,
            "CSV line 3: duplicate row label `north, a`",
        ),
        (
            &*valid_fits,
            &malformed_csv,
            &*axes,
            "CSV line 3, column 3: unclosed quote",
        ),
        (&*valid_fits, CSV, duplicate_key.as_bytes(), "duplicate"),
    ] {
        let dir = tempfile::tempdir().unwrap();
        for (path, bytes) in [
            ("example.plumb", SOURCE.as_bytes()),
            ("axes.json", axes),
            ("flux.csv", csv.as_bytes()),
            ("observations.fits", fits),
        ] {
            fs::write(dir.path().join(path), bytes).unwrap();
        }
        let lock_error = lock_dir(dir.path()).unwrap_err().to_string();
        assert!(lock_error.contains(detail), "{lock_error}");
        let report = pure_check(SOURCE, fits, csv.as_bytes(), axes);
        assert!(
            report.diagnostics.iter().any(|diag| {
                diag.code == Code::InvalidDataArtifact && diag.message.contains(detail)
            }),
            "{:?}",
            report.diagnostics
        );
    }
}

#[test]
fn table_manifest_mismatches_name_the_axis_and_the_disagreeing_data() {
    let valid_fits = fits("GZIP_1", GZIP1, b"south    ");
    let wrong_label = fits("GZIP_1", GZIP1, b"east     ");
    let short_csv = CSV.lines().take(2).collect::<Vec<_>>().join("\n");
    let wrong_object = CSV.replace("object B", "object C");
    for (fits, csv, expected) in [
        (
            &valid_fits,
            short_csv.as_str(),
            "CSV table has 1 rows, but axis manifest `ax` expects 2",
        ),
        (
            &wrong_label,
            CSV,
            "FITS row 2 label `east` does not match axis manifest `ax` coordinate `south`",
        ),
        (
            &valid_fits,
            wrong_object.as_str(),
            "CSV row 2 object `object C` does not match axis manifest `ax` object `object B`",
        ),
    ] {
        let report = pure_check(SOURCE, fits, csv.as_bytes(), &axes());
        assert!(
            report.diagnostics.iter().any(|diag| {
                diag.code == Code::ArtifactShapeMismatch && diag.message == expected
            }),
            "{:#?}",
            report.diagnostics
        );
    }
}

#[test]
fn hdu_selection_errors_are_fail_closed() {
    let fits = fits("GZIP_1", GZIP1, b"south    ");
    let axes = axes();
    for (replacement, detail) in [
        ("", "ambiguous FITS extensions"),
        ("hdu 0", "positive 1-based"),
        ("hdu 4", "missing FITS HDU index"),
        (r#"hdu "MISSING""#, "missing FITS HDU EXTNAME"),
        ("hdu 3 hdu 2", "duplicate `hdu` pin"),
    ] {
        let source = SOURCE.replace("hdu 3", replacement);
        let report = pure_check(&source, &fits, CSV.as_bytes(), &axes);
        assert!(
            report
                .diagnostics
                .iter()
                .any(|diag| diag.message.contains(detail)),
            "{:?}",
            report.diagnostics
        );
    }
}

#[test]
fn quoted_csv_covariance_retains_exact_decimals_for_gls() {
    use crate::support::Case;

    let source = r#"
role sample.flux: Dimensionless
artifact rows_axis: Axes from "rows.json"
artifact parameters: Axes from "params.json"
artifact design: CSV layout matrix from "design.csv" axes parameters, rows_axis
artifact covariance: CSV layout matrix from "cov.csv" axes rows_axis
artifact data: CSV from "data.csv" axes rows_axis
measurement fluxes: Vector[rows_axis, Dimensionless] {
  value data["flux"]
  noise gaussian(cov = covariance)
}
fit mean: fluxes ~ linear(design) as q
  accept chi2 <= 1
  by validated_gls
"#;
    let manifest = |id, rows: &[&str]| {
        serde_json::to_vec(&json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": id,
            "items": rows.iter().map(|&label| json!({
                "id": label, "role": "sample.flux", "unit": "1", "coordinate": ""
            })).collect::<Vec<_>>(),
        }))
        .unwrap()
    };
    let fixture = |source| {
        Case::inline("quoted_fit.plumb", source)
            .with_artifact("rows_axis", manifest("rows", &["a", "b"]))
            .with_artifact("parameters", manifest("params", &["mean"]))
            .with_artifact("design", b"\"1\",\"1\"".to_vec())
            .with_artifact("data", b"\"flux\"\n\"1\"\n\"2\"".to_vec())
            .with_artifact("covariance", b"\"2\",\"0.5\"\n\"0.5\",\"1\"".to_vec())
    };
    let result = fixture(source).check();
    result.assert_clean();
    result.assert_class("mean", "compared");
    fixture(&source.replace("<= 1", "<= 0.25"))
        .check()
        .assert_class("mean", "conflict");
}

const JOINT_FITS: &str = r#"
role sample.flux: Dimensionless
artifact ax: Axes from "axes.json" rows 2
artifact optical: FITS[Dimensionless] from "observations.fits" hdu "OPTICAL" axes ax labels "id" objects "object"
artifact radio: FITS[Dimensionless] from "observations.fits" hdu "RADIO" axes ax labels "id" objects "object"
measurement seen_optical: Vector[ax, Dimensionless] {
  value optical["flux"]
  noise gaussian(sigma = 1)
}
measurement seen_radio: Vector[ax, Dimensionless] {
  value radio["flux"]
  noise gaussian(sigma = 1)
}
theory zero {
  predict sample.flux = 0
}
compare joint: seen_optical, seen_radio ~ zero accept chi2 <= 30 by gaussian_ldlt
"#;

fn joint_fits_report(source: &str) -> (Report, String) {
    let mut file = empty_primary();
    extend_flux_table(&mut file, "OPTICAL", [1., 2.], b"south    ");
    extend_flux_table(&mut file, "RADIO", [3., 4.], b"south    ");
    let report = pure_check(source, &file, &[], &axes());
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    (report, sha256_hex(&file))
}

#[test]
fn distinct_fits_extensions_in_one_file_compare_jointly() {
    let (report, file_sha) = joint_fits_report(JOINT_FITS);
    let joint = &report.findings["joint"];
    let Disposition::Evaluated {
        outcome: Outcome::Compared { record },
    } = &joint.disposition
    else {
        panic!("{joint:#?}");
    };
    assert_eq!(joint.measures["chi2"], "30");
    let optical = sha256_hex(format!("{file_sha}#hdu2").as_bytes());
    let radio = sha256_hex(format!("{file_sha}#hdu3").as_bytes());
    assert_eq!(record.observation_sha256, format!("{optical};{radio}"));
}

#[test]
fn provenance_uses_the_whole_fits_file_across_extensions() {
    let pins = format!(
        r#"producer "extract.py" sha256 "{}" input "raw.fits" sha256 "{}""#,
        sha256_hex(b"producer"),
        sha256_hex(b"raw")
    );
    let source = JOINT_FITS.replace(
        r#"objects "object""#,
        &format!(r#"objects "object" {pins}"#),
    );
    let (report, file_sha) = joint_fits_report(&source);
    assert_eq!(report.artifact_provenance.len(), 1);
    assert_eq!(
        report.artifact_provenance[&file_sha].script.path,
        "extract.py"
    );
    assert_eq!(report.findings, joint_fits_report(JOINT_FITS).0.findings);
}

#[test]
fn alternate_pins_for_one_fits_extension_are_duplicate_data() {
    let (report, _) = joint_fits_report(&JOINT_FITS.replace(r#"hdu "RADIO""#, "hdu 2"));
    let joint = &report.findings["joint"];
    assert!(
        matches!(
            joint.disposition,
            Disposition::Blocked {
                reason: RefusalReason::UnknownDatasetDependence,
                ..
            }
        ),
        "{joint:#?}"
    );
    assert_eq!(joint.measures["overlap.class"], "Duplicate");
}

#[test]
fn numeric_fits_label_columns_are_metadata_in_typed_tables() {
    let mut file = empty_primary();
    let mut data = Vec::new();
    for (id, flux) in [(1i32, 2f64), (2, 3.)] {
        data.extend(id.to_be_bytes());
        data.extend(flux.to_be_bytes());
    }
    extend_hdu(
        &mut file,
        &[
            "XTENSION= 'BINTABLE'",
            "BITPIX  = 8",
            "NAXIS   = 2",
            "NAXIS1  = 12",
            "NAXIS2  = 2",
            "PCOUNT  = 0",
            "GCOUNT  = 1",
            "TFIELDS = 2",
            "TTYPE1  = 'id'",
            "TFORM1  = '1J'",
            "TTYPE2  = 'flux'",
            "TFORM2  = '1D'",
        ],
        &data,
    );
    let items = ["1", "2"].map(
        |id| json!({ "id": id, "role": "sample.flux", "unit": "Dimensionless", "coordinate": "" }),
    );
    let axes = serde_json::to_vec(&json!({
        "schema_version": "plumb.axis_manifest/v1",
        "id": "observations",
        "items": items
    }))
    .unwrap();
    let source = r#"
role sample.flux: Dimensionless
artifact ax: Axes from "axes.json"
artifact observations: FITS[Dimensionless] from "observations.fits" axes ax labels "id"
claim checksum: sum(row in observations, row["flux"]) == 5
  expect conditional_result
  by exact_rational
"#;
    let report = pure_check(source, &file, &[], &axes);
    assert!(report.diagnostics.is_empty(), "{:#?}", report.diagnostics);
    assert_eq!(
        report.findings["checksum"].disposition.class_key(),
        "conditional_result"
    );
}

// Independent gzip members for 65-by-65 binary64 covariance matrices I and 4I.
const COVARIANCE_1: &[u8] = &[
    31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 237, 210, 49, 17, 0, 32, 12, 0, 49, 156, 213, 191, 27, 36,
    116, 130, 123, 17, 137, 134, 204, 61, 240, 141, 15, 132, 15, 148, 15, 148, 15, 148, 15, 148,
    15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15,
    148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148,
    15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15,
    148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148,
    15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15,
    148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 212, 251, 176, 116, 3, 7, 48, 8, 132, 0, 0,
];
const COVARIANCE_4: &[u8] = &[
    31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 237, 210, 49, 17, 0, 32, 12, 0, 49, 36, 32, 169, 254, 85,
    117, 130, 123, 17, 137, 134, 204, 61, 240, 141, 15, 132, 15, 148, 15, 148, 15, 148, 15, 148,
    15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15,
    148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148,
    15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15,
    148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148,
    15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 148, 15,
    148, 15, 148, 15, 148, 15, 148, 15, 148, 15, 212, 251, 176, 92, 214, 244, 219, 8, 132, 0, 0,
];

#[test]
fn dense_fits_covariance_memo_distinguishes_extensions_and_reuses_aliases() {
    struct Memo(BTreeMap<String, Arc<SpdCertificate>>);
    impl CertificateMemo for Memo {
        fn spd(&self, key: &SpdKey<'_>) -> Option<Arc<SpdCertificate>> {
            self.0.get(&key.digest("multi-hdu-test")).cloned()
        }
    }

    let mut file = empty_primary();
    extend_covariance(&mut file, "UNIT", 65, "GZIP_1", &[COVARIANCE_1]);
    extend_covariance(&mut file, "WIDE", 65, "GZIP_1", &[COVARIANCE_4]);
    let axes = serde_json::to_vec(&json!({
        "schema_version": "plumb.axis_manifest/v1",
        "id": "observations",
        "items": (0..65).map(|i| json!({
            "id": format!("row_{i}"), "role": "sample.flux", "unit": "Dimensionless", "coordinate": ""
        })).collect::<Vec<_>>()
    }))
    .unwrap();
    let source = r#"
role sample.flux: Dimensionless
artifact ax: Axes from "axes.json"
artifact unit_cov: FITS from "observations.fits" hdu "UNIT" axes ax, ax
artifact wide_cov: FITS from "observations.fits" hdu "WIDE" axes ax, ax
artifact alias_cov: FITS from "observations.fits" hdu 2 axes ax, ax
measurement unit: Vector[ax, Dimensionless] {
  value 2
  noise gaussian(cov = unit_cov)
}
measurement wide: Vector[ax, Dimensionless] {
  value 2
  noise gaussian(cov = wide_cov)
}
measurement alias: Vector[ax, Dimensionless] {
  value 2
  noise gaussian(cov = alias_cov)
}
theory zero {
  predict sample.flux = 0
}
compare check_unit: unit ~ zero accept chi2 <= 100 by gaussian_ldlt
compare check_wide: wide ~ zero accept chi2 <= 100 by gaussian_ldlt
compare check_alias: alias ~ zero accept chi2 <= 100 by gaussian_ldlt
"#;
    let sources = [SourceFile::new("dense_fits.plumb", source)];
    let store = store(&file, &[], &axes);
    let library = std_modules();
    let mut memo = Memo(BTreeMap::new());
    let run = |memo: &Memo| {
        check_with_modules_and_memo(&sources, &library, &store, memo, "multi-hdu-test")
    };
    let (cold, certificates) = run(&memo);
    assert!(cold.diagnostics.is_empty(), "{:#?}", cold.diagnostics);
    assert_eq!(
        cold.findings["check_unit"].disposition.class_key(),
        "conflict"
    );
    assert_eq!(
        cold.findings["check_alias"].disposition.class_key(),
        "conflict"
    );
    assert_eq!(
        cold.findings["check_wide"].disposition.class_key(),
        "compared"
    );
    assert_eq!(certificates.len(), 2);
    for cert in certificates {
        memo.0
            .insert(cert.memo_key().unwrap().into(), Arc::new(cert));
    }
    let (warm, fresh) = run(&memo);
    assert!(fresh.is_empty());
    assert_eq!(warm.findings, cold.findings);
}

#[test]
fn binary64_matrix_artifacts_evaluate_as_rectangular_arrays() {
    let source = r#"
role sample.flux
artifact observations: Axes from "axes.json" rows 2
artifact input_axis: Axes from "input.json" rows 1
artifact window: FITS[1e-1 m] from "observations.fits" axes observations, input_axis
artifact column: CSV from "flux.csv" axes input_axis, input_axis layout matrix
def projected = matvec(window, column[0])
claim agrees: len(window) == 2 and projected[1] == 6 m expect conditional_result by exact_rational
claim disagrees: projected[0] == 6 m expect conflict by exact_rational
claim out_of_range: projected[2] == 0 m expect blocked domain_violation by exact_rational
"#;
    let mut image = Vec::new();
    extend_hdu(
        &mut image,
        &[
            "SIMPLE  = T",
            "BITPIX  = -64",
            "NAXIS   = 2",
            "NAXIS1  = 1",
            "NAXIS2  = 2",
        ],
        &[10.0_f64.to_be_bytes(), 20.0_f64.to_be_bytes()].concat(),
    );
    let mut store = store(&image, b"3\n", &axes());
    let input = br#"{"schema_version":"plumb.axis_manifest/v1","id":"input_axis","items":[{"id":"sample","role":"sample.flux","unit":"1","coordinate":""}]}"#;
    store.insert_path("input.json", sha256_hex(input), input.to_vec());
    let report = check(&[SourceFile::new("example.plumb", source)], &store);
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(report.expectations.len(), 3);
    for (name, passed) in &report.expectations {
        assert!(*passed, "{name}: {:?}", report.findings[name]);
    }
}
