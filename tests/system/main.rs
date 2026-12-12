//! Live system tests: repository invariants, the exact oracle, examples, ladder, and UI fixtures.
#[path = "../support/mod.rs"]
mod support;

mod audit;
mod audit_cache;
mod block_budgets;
mod camb_point;
mod class_point;
mod contours;
mod cosmology_supersedes;
mod data_cache;
mod data_formats;
mod docs;
mod empirical_columns;
mod examples;
mod fit_lineage;
mod gls;
mod hubble_scopes;
mod includes_double_count;
mod inline_empirical_imports;
mod ladder;
mod matrix_includes;
mod module_cache;
mod native_reductions;
mod oracle_self;
mod prerequisites;
mod provenance;
mod purity;
mod quartic_emg_magnitude;
mod receipt_tools;
mod receipts;
mod runner;
mod scalar_origins;
mod schemas;
mod serve;
mod sirens;
mod statistic_cells;
mod stream1_gravity;
mod surface;
mod table_folds;
mod ui;

fn assert_cli_refused(output: std::process::Output, message: &str) {
    assert_eq!(output.status.code(), Some(2), "{output:?}");
    let diagnostic: serde_json::Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(diagnostic["status"], "error");
    assert!(
        diagnostic["message"].as_str().unwrap().contains(message),
        "{diagnostic}"
    );
}

#[test]
#[ignore = "release resource gate for the R22-shaped synthetic covariance"]
fn validated_ldlt_r22_shape() {
    use plumb::domain::data::DenseArtifact;
    use plumb::evaluate::linalg::SpdCertificate;
    use std::time::Instant;
    let n = 3492;
    let mut a = vec![0.; n * n];
    for i in 0..n {
        for j in (i / 73 * 73)..((i / 73 + 1) * 73).min(n) {
            a[i * n + j] = if i == j { 1.25 } else { 0.25 };
        }
    }
    let data = DenseArtifact {
        shape: vec![n, n],
        data: a.into(),
        exact: true,
    };
    let start = Instant::now();
    let cert = SpdCertificate::certify(&data).unwrap();
    let cold = start.elapsed();
    let columns = (0..48)
        .map(|j| {
            (0..n)
                .map(|i| {
                    if j == 0 {
                        1.
                    } else {
                        ((i + 3 * j) % 11) as f64 / 8.
                    }
                })
                .collect()
        })
        .collect::<Vec<_>>();
    let radii = vec![vec![0.; n]; 48];
    let start = Instant::now();
    let g = cert.gram_scaled(&columns, &radii).unwrap();
    let gram = start.elapsed();
    assert!(g[0][0].lo > plumb::evaluate::num::q_zero());
    #[cfg(target_os = "linux")]
    let rss = std::fs::read_to_string("/proc/self/status")
        .unwrap()
        .lines()
        .find_map(|l| l.strip_prefix("VmHWM:"))
        .unwrap()
        .split_whitespace()
        .next()
        .unwrap()
        .parse::<usize>()
        .unwrap();
    #[cfg(not(target_os = "linux"))]
    let rss = 0;
    eprintln!("synthetic n={n} k=48 cold={cold:?} gram={gram:?} VmHWM={rss} KiB");
    assert!(cold.as_secs_f64() <= 10. && gram.as_secs_f64() <= 1. && rss <= 512 * 1024);
}

fn write_tower(root: &std::path::Path) -> std::path::PathBuf {
    let dir = root.join("cosmology/derivation_tower");
    std::fs::create_dir_all(&dir).unwrap();
    for name in ["action", "background", "audit"] {
        let file = format!("{name}.plumb");
        std::fs::copy(
            std::path::Path::new("examples/cosmology/derivation_tower").join(&file),
            dir.join(&file),
        )
        .unwrap();
    }
    plumb::runner::lock_dir(root).unwrap();
    dir
}
