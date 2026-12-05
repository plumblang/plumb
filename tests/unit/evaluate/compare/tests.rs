mod bounded_boxes;
mod residual_covariance;
mod unspecified_uncertainty;

use num_traits::{Signed, ToPrimitive};
use plumb::check::MemoryStore;
use plumb::domain::ConflictKind;
use plumb::domain::Disposition;
use plumb::domain::ExecutionState;
use plumb::domain::Finding;
use plumb::domain::Outcome;
use plumb::domain::RefusalReason;
use plumb::evaluate::compare::eval::{
    BJet, Ctx, Env, Ev, EvalError, Field, MPoly, RowCtx, V, power,
};
use plumb::evaluate::compare::forward::parse_coordinate;
use plumb::evaluate::compare::*;
use plumb::evaluate::num::Interval;
use plumb::evaluate::num::Q;
use plumb::evaluate::num::UnitScale;
use plumb::evaluate::num::q_from_str;
use plumb::evaluate::num::q_int;
use plumb::evaluate::num::q_one;
use plumb::evaluate::num::q_rat;
use plumb::evaluate::num::q_zero;
use plumb::evaluate::num::unit_symbol_scale;
use plumb::syntax::ast::Expr;
use plumb::syntax::diag::Severity;
use plumb::syntax::elab::elaborate;
use plumb::syntax::ir::ElaboratedProgram;
use plumb::syntax::ir::ResolvedProgram;
use plumb::syntax::parser::parse;
use plumb::syntax::resolve::resolve_modules;
use plumb::syntax::span::{FileId, SourceFile};
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::collections::BTreeSet;

const DATA: &[(&str, &[u8])] = &[
    (
        "desi_bao.axes.json",
        include_bytes!("../../../../examples/data/desi_bao.axes.json"),
    ),
    (
        "desi_bao.cov.json",
        include_bytes!("../../../../examples/data/desi_bao.cov.json"),
    ),
    (
        "desi_bao.table.json",
        include_bytes!("../../../../examples/data/desi_bao.table.json"),
    ),
    (
        "desi_bao.template.json",
        include_bytes!("../../../../examples/data/desi_bao.template.json"),
    ),
    (
        "ngc3198.axes.json",
        include_bytes!("../../../../examples/data/ngc3198.axes.json"),
    ),
    (
        "ngc3198.table.json",
        include_bytes!("../../../../examples/data/ngc3198.table.json"),
    ),
    (
        "sn.axes.json",
        include_bytes!("../../../../examples/data/sn.axes.json"),
    ),
    (
        "sn.cov_stat.json",
        include_bytes!("../../../../examples/data/sn.cov_stat.json"),
    ),
    (
        "sn.table.json",
        include_bytes!("../../../../examples/data/sn.table.json"),
    ),
];

const DESI: &str = include_str!("../../../../examples/cosmology/desi_bao.plumb");
const JOINT: &str = include_str!("../../../../examples/cosmology/joint_mean.plumb");
const ROTATION: &str = include_str!("../../../../examples/cosmology/rotation_curve.plumb");
const SN: &str = include_str!("../../../../examples/cosmology/sn_photometry.plumb");
const LIV: &str = include_str!("../../../../examples/gravity/lorentz_violation.plumb");
const STATIC: &str = include_str!("../../../../examples/gravity/static_support.plumb");
const MUON: &str = include_str!("../../../../examples/particle/muon_g2.plumb");
const BELL: &str = include_str!("../../../../examples/quantum/bell_chsh.plumb");
const LAMB: &str = include_str!("../../../../examples/quantum/lamb_shift.plumb");

pub(super) fn empty_program() -> ElaboratedProgram {
    elaborate(ResolvedProgram::default(), &[], &MemoryStore::default()).0
}

fn sha(bytes: &[u8]) -> String {
    Sha256::digest(bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

fn data(name: &str) -> serde_json::Value {
    let bytes = DATA.iter().find(|(n, _)| *n == name).unwrap().1;
    serde_json::from_slice(bytes).unwrap()
}

#[derive(Clone)]
struct Case {
    src: String,
    paths: BTreeMap<String, String>,
    blobs: BTreeMap<String, Vec<u8>>,
}

impl Case {
    fn new(src: &str) -> Self {
        let mut paths = BTreeMap::new();
        let mut blobs = BTreeMap::new();
        for (name, bytes) in DATA {
            let digest = sha(bytes);
            paths.insert(format!("data/{name}"), digest.clone());
            blobs.insert(digest, bytes.to_vec());
        }
        Self {
            src: src.to_string(),
            paths,
            blobs,
        }
    }

    fn edit(mut self, from: &str, to: &str) -> Self {
        assert!(self.src.contains(from), "edit anchor `{from}` missing");
        self.src = self.src.replacen(from, to, 1);
        self
    }

    /// Replace the bytes of the artifact `original` (`"desi_bao.table.json"`).
    fn artifact(mut self, original: &str, value: &serde_json::Value) -> Self {
        let bytes = serde_json::to_vec_pretty(value).unwrap();
        let digest = sha(&bytes);
        self.paths
            .insert(format!("data/{original}"), digest.clone());
        self.blobs.insert(digest, bytes);
        self
    }

    fn without(mut self, original: &str) -> Self {
        if let Some(digest) = self.paths.get(&format!("data/{original}")).cloned() {
            self.blobs.remove(&digest);
        }
        self
    }

    fn edit_all(mut self, from: &str, to: &str) -> Self {
        assert!(self.src.contains(from), "edit anchor `{from}` missing");
        self.src = self.src.replace(from, to);
        self
    }

    fn blob(mut self, path: &str, bytes: Vec<u8>) -> Self {
        let digest = sha(&bytes);
        self.paths.insert(path.to_string(), digest.clone());
        self.blobs.insert(digest, bytes);
        self
    }

    fn run(&self) -> BTreeMap<String, Finding> {
        self.run_with(true)
    }

    /// Evaluates even when the elaborator reports errors, to exercise the kernel's own gates.
    fn run_lenient(&self) -> BTreeMap<String, Finding> {
        self.run_with(false)
    }

    fn run_with(&self, strict: bool) -> BTreeMap<String, Finding> {
        let mut store = MemoryStore::default();
        for (path, digest) in &self.paths {
            store.pin_path(path.clone(), digest.clone());
        }
        for (digest, bytes) in &self.blobs {
            store.insert(digest.clone(), bytes.clone());
        }
        let file = SourceFile::with_id(FileId(0), "case.plumb", self.src.clone());
        let parsed = parse(&file);
        let (resolved, mut diags) = resolve_modules(&[parsed.module]);
        diags.extend(parsed.diagnostics);
        let (elab, more) = elaborate(resolved, std::slice::from_ref(&file), &store);
        diags.extend(more);
        let errors: Vec<_> = diags
            .iter()
            .filter(|d| d.severity == Severity::Error)
            .map(|d| d.message.clone())
            .collect();
        assert!(!strict || errors.is_empty(), "diagnostics: {errors:?}");
        elab.resolved
            .compares
            .values()
            .map(|c| (c.name.clone(), evaluate_compare(&elab, c)))
            .collect()
    }
}

fn q(s: &str) -> Q {
    q_from_str(s).unwrap()
}

fn measure(f: &Finding, key: &str) -> Q {
    let raw = f
        .measures
        .get(key)
        .unwrap_or_else(|| panic!("`{}` lacks `{key}`: {:?}", f.obligation_id, f.measures));
    q(raw)
}

fn class(f: &Finding) -> &'static str {
    f.disposition.class_key()
}

fn blocked(f: &Finding) -> (RefusalReason, Option<String>) {
    match &f.disposition {
        Disposition::Blocked {
            reason, blocked_by, ..
        } => (*reason, blocked_by.clone()),
        other => panic!("`{}` not blocked: {other:?}", f.obligation_id),
    }
}

fn conflict_kind(f: &Finding) -> ConflictKind {
    match &f.disposition {
        Disposition::Evaluated {
            outcome: Outcome::Conflict { kind, .. },
        } => *kind,
        other => panic!("`{}` not a conflict: {other:?}", f.obligation_id),
    }
}

fn assert_canonical(f: &Finding) {
    for (k, v) in &f.measures {
        assert!(
            !v.contains('.') && !v.contains('e'),
            "`{}`.{k} = {v} is not a canonical rational",
            f.obligation_id
        );
    }
}

#[test]
fn manifest_coordinate_products_match_source_unit_arithmetic() {
    let parsec = unit_symbol_scale("pc").unwrap();
    let scaled = |unit: &str| {
        parse_coordinate(&format!("x=1 {unit}"))
            .unwrap()
            .remove(0)
            .unit_scale
    };
    assert_eq!(
        scaled("kpc/s*d"),
        UnitScale::si(q_int(86_400_000)).mul(&parsec).unwrap()
    );
    assert_ne!(scaled("kpc/s*d"), scaled("kpc/s/d"));
    assert_eq!(scaled("kpc/s*d^-1"), scaled("kpc/s/d"));
    assert!(parse_coordinate("x=1 kpc/s**d").is_err());
}

#[test]
fn shipped_axis_coordinates_parse() {
    let examples = [
        include_str!("../../../../examples/data/daya_bay_621d_capture_channels.axes.json"),
        include_str!("../../../../examples/data/daya_bay_621d_capture_parameters.axes.json"),
        include_str!("../../../../examples/data/desi_bao.axes.json"),
        include_str!("../../../../examples/data/ngc3198.axes.json"),
        include_str!("../../../../examples/data/sn.axes.json"),
        include_str!("../../../../examples/data/synthetic_flux.axes.json"),
    ];
    for text in plumb::stdlib::EMBEDDED_STD_ARTIFACTS
        .iter()
        .filter(|(name, _)| name.ends_with("axes.json"))
        .map(|(_, text)| *text)
        .chain(examples)
    {
        let manifest: plumb::syntax::ir::AxesArtifact = serde_json::from_str(text).unwrap();
        for row in manifest.items {
            assert!(
                parse_coordinate(&row.coordinate).is_ok(),
                "{}: `{}`",
                manifest.id,
                row.coordinate
            );
        }
    }
}

#[test]
fn joint_mean_sums_independent_anchors() {
    let out = Case::new(JOINT).run();
    for name in ["anchor_1_alone", "anchor_2_alone"] {
        assert_eq!(class(&out[name]), "compared");
        assert_eq!(measure(&out[name], "chi2"), q_zero());
    }
    let joint = &out["joint_anchors"];
    assert_eq!(conflict_kind(joint), ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(measure(joint, "chi2"), q_int(200));
    assert_eq!(
        joint.bridge_id.as_deref(),
        Some("shared_mean.statistics.shared_mean")
    );
    assert_eq!(joint.active_biases, ["anchor_1.noise", "anchor_2.noise"]);

    let shifted = Case::new(JOINT)
        .edit("= 2 +-", "= 3/10 +-")
        .edit("at theta = 1\n", "at theta = 1 / 10\n")
        .run();
    assert_eq!(
        class(&shifted["joint_anchors"]),
        "compared",
        "{:?}",
        shifted["joint_anchors"]
    );
    assert_eq!(measure(&shifted["joint_anchors"], "chi2"), q_int(5));

    let cut = Case::new(JOINT)
            .edit(
                "= 0 +- 1 / 10\n  assuming stat.independent_gaussian_anchors",
                "= 0 +- 1 / 10 {\n  assuming stat.independent_gaussian_anchors\n  select truncate observed x < 1\n}",
            )
            .run();
    assert_eq!(
        blocked(&cut["anchor_1_alone"]),
        (
            RefusalReason::UnconsumedBias,
            Some("anchor_1.select".to_string())
        )
    );
}

#[test]
fn muon_branches_and_joint_refusal() {
    let out = Case::new(MUON).run();
    let old = &out["muon_vs_dispersive_2020"];
    assert_eq!(conflict_kind(old), ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(measure(old, "residual"), q("523/2"));
    let chi2_old = q("261.5") * q("261.5") / (q("14.5") * q("14.5") + q_int(43 * 43));
    assert_eq!(measure(old, "chi2"), chi2_old);
    let new = &out["muon_vs_lattice_2025"];
    assert_eq!(class(new), "compared");
    assert_eq!(measure(new, "residual"), q("77/2"));
    assert_eq!(
        blocked(&out["muon_vs_both_branches"]),
        (RefusalReason::UnknownDatasetDependence, None)
    );
    let single = Case::new(MUON)
        .edit("joint(a_mu_sm_2020, a_mu_sm_2025)", "a_mu_sm_2025")
        .run();
    assert_eq!(class(&single["muon_vs_both_branches"]), "compared");
    for f in out.values() {
        assert_canonical(f);
    }
}

#[test]
fn desi_template_chi2_is_exact() {
    let out = Case::new(DESI).run();
    let t = &out["desi_vs_synthetic_template"];
    assert_eq!(class(t), "compared");
    assert_eq!(measure(t, "chi2"), q("3229/2100"));
    assert_eq!(
        blocked(&out["desi_without_cdm"]),
        (
            RefusalReason::IncompatibleConditioning,
            Some("ontology.cold_dark_matter".to_string())
        )
    );
}

#[test]
fn desi_cdm_bridge_encloses_the_reference_chi2() {
    let out = Case::new(DESI).run();
    let f = &out["desi_with_cdm"];
    assert_eq!(class(f), "compared");
    assert_eq!(
        f.bridge_id.as_deref(),
        Some("flat_flrw_free_ruler.bao_ratios")
    );
    let (lo, hi) = (measure(f, "chi2.lo"), measure(f, "chi2.hi"));
    assert!(
        lo <= q("11.229058808") && q("11.229058807") <= hi,
        "[{lo}, {hi}]"
    );
    assert!(
        &hi - &lo < q("1e-6"),
        "width {}",
        (&hi - &lo).to_f64().unwrap_or(0.0)
    );
    assert_canonical(f);

    let shifted = Case::new(DESI)
        .edit(
            "Omega_m = 0.2975\n  accept chi2 <= 22.362\n  by",
            "Omega_m = 0.3100\n  accept chi2 <= 22.362\n  by",
        )
        .run();
    let s = &shifted["desi_with_cdm"];
    assert_eq!(conflict_kind(s), ConflictKind::DeclaredBudgetExceeded);
    let (lo, hi) = (measure(s, "chi2.lo"), measure(s, "chi2.hi"));
    assert!(
        lo <= q("24.892352208") && q("24.892352206") <= hi,
        "[{lo}, {hi}]"
    );
}

fn swap_rows(v: &serde_json::Value, key: &str, i: usize, j: usize) -> serde_json::Value {
    let mut v = v.clone();
    v[key].as_array_mut().unwrap().swap(i, j);
    v
}

#[test]
fn desi_axis_gates() {
    let table = data("desi_bao.table.json");
    let swapped = Case::new(DESI)
        .artifact("desi_bao.table.json", &swap_rows(&table, "rows", 11, 12))
        .run();
    assert_eq!(
        blocked(&swapped["desi_vs_synthetic_template"]).0,
        RefusalReason::AxisMismatch
    );

    let axes = swap_rows(&data("desi_bao.axes.json"), "items", 11, 12);
    let ax_sha = sha(&serde_json::to_vec_pretty(&axes).unwrap());
    let with_sha = |mut v: serde_json::Value| {
        v["axis_manifest_sha256"] = serde_json::Value::String(ax_sha.clone());
        v
    };
    let mut cov = data("desi_bao.cov.json");
    cov["labels"].as_array_mut().unwrap().swap(11, 12);
    let entries = cov["entries"].as_array_mut().unwrap();
    entries.swap(11, 12);
    for row in entries.iter_mut() {
        row.as_array_mut().unwrap().swap(11, 12);
    }
    let permuted = Case::new(DESI)
        .artifact("desi_bao.axes.json", &axes)
        .artifact(
            "desi_bao.table.json",
            &with_sha(swap_rows(&table, "rows", 11, 12)),
        )
        .artifact(
            "desi_bao.template.json",
            &with_sha(swap_rows(&data("desi_bao.template.json"), "rows", 11, 12)),
        )
        .artifact("desi_bao.cov.json", &with_sha(cov))
        .run();
    let t = &permuted["desi_vs_synthetic_template"];
    assert_eq!(measure(t, "chi2"), q("3229/2100"));
    assert_eq!(class(&permuted["desi_with_cdm"]), "compared");
}

#[test]
fn desi_covariance_and_asset_gates() {
    let cov = data("desi_bao.cov.json");
    for (i, j, v) in [(1, 2, "-0.064"), (0, 0, "-0.0064")] {
        let mut bad = cov.clone();
        bad["entries"][i][j] = serde_json::Value::String(v.to_string());
        bad["entries"][j][i] = serde_json::Value::String(v.to_string());
        let out = Case::new(DESI).artifact("desi_bao.cov.json", &bad).run();
        assert_eq!(
            blocked(&out["desi_vs_synthetic_template"]).0,
            RefusalReason::NonPositiveDefiniteCovariance
        );
    }
    let missing = Case::new(DESI).without("desi_bao.cov.json").run();
    for name in ["desi_vs_synthetic_template", "desi_with_cdm"] {
        assert_eq!(
            blocked(&missing[name]),
            (RefusalReason::MissingAsset, Some("desi_cov".to_string()))
        );
    }
    let no_values = Case::new(DESI).without("desi_bao.table.json").run();
    for name in ["desi_vs_synthetic_template", "desi_with_cdm"] {
        assert_eq!(
            blocked(&no_values[name]),
            (RefusalReason::MissingAsset, Some("desi_values".to_string()))
        );
    }
    let mut hole_case = Case::new(DESI);
    hole_case.paths.remove("data/desi_bao.cov.json");
    let hole = hole_case.run();
    assert_eq!(
        blocked(&hole["desi_vs_synthetic_template"]).0,
        RefusalReason::MissingAsset
    );
}

fn with_eta(eta: &str) -> BTreeMap<String, Finding> {
    Case::new(BELL)
        .edit("def eta_weihs = 1 / 20", &format!("def eta_weihs = {eta}"))
        .run()
}

#[test]
fn bell_null_tests_and_larsson_sweep() {
    let out = Case::new(BELL).run();
    let five = &out["hensen_excludes_local_at_5pct"];
    assert_eq!(conflict_kind(five), ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(measure(five, "p_value"), q("39/1000"));
    assert_eq!(class(&out["hensen_excludes_local_at_1pct"]), "compared");
    assert_eq!(
        blocked(&out["weihs_naive"]),
        (
            RefusalReason::UnconsumedBias,
            Some("weihs_1998.select".to_string())
        )
    );
    let fair = &out["weihs_fair_sampling"];
    assert_eq!(conflict_kind(fair), ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(measure(fair, "excess"), q("73/2"));

    for (eta, bound, excess, conflicts) in [
        ("1/20", "4", "-127/2", false),
        ("400/473", "273/100", "0", false),
        ("401/473", "1090/401", "473/802", false),
        ("401/463", "1050/401", "4473/802", true),
    ] {
        let out = with_eta(eta);
        let f = &out["weihs_efficiency_aware"];
        assert_eq!(measure(f, "bound"), q(bound), "eta = {eta}");
        assert_eq!(measure(f, "excess"), q(excess), "eta = {eta}");
        assert_eq!(class(f), if conflicts { "conflict" } else { "compared" });
        assert_eq!(
            blocked(&out["weihs_naive"]).0,
            RefusalReason::UnconsumedBias
        );
    }
    let dropped = Case::new(BELL)
        .edit(
            "  assuming stat.fair_sampling\n  accept excess",
            "  accept excess",
        )
        .run();
    assert_eq!(
        blocked(&dropped["weihs_fair_sampling"]).1.as_deref(),
        Some("weihs_1998.select")
    );
}

#[test]
fn static_support_conditioning_and_bridges() {
    let out = Case::new(STATIC).run();
    let gr = &out["gr_vs_cassini"];
    assert_eq!(class(gr), "compared");
    assert_eq!(measure(gr, "chi2"), q("441/529"));
    let lapse = &out["lapse_vs_cassini"];
    assert_eq!(conflict_kind(lapse), ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(measure(lapse, "predicted"), q_int(-1));
    let r = q("2.1e-5") + q_one();
    assert_eq!(
        measure(lapse, "chi2"),
        &r * &r / (q("2.3e-5") * q("2.3e-5"))
    );
    assert_eq!(
        blocked(&out["yukawa_vs_cassini"]),
        (
            RefusalReason::IncompatibleConditioning,
            Some("regime.ppn_expandable".to_string())
        )
    );
    assert_eq!(
        blocked(&out["yukawa_vs_torsion_balance"]).0,
        RefusalReason::MissingBridge
    );

    let granted = Case::new(STATIC)
            .edit(
                "assume regime.static_spherical_vacuum\n  def support_ratio(x) = 1 + alpha",
                "assume regime.static_spherical_vacuum, regime.ppn_expandable, ontology.universal_metric_coupling\n  def support_ratio(x) = 1 + alpha",
            )
            .run();
    assert_eq!(
        blocked(&granted["yukawa_vs_cassini"]).0,
        RefusalReason::MissingBridge
    );

    let bridged = Case::new(STATIC)
            .edit(
                "compare yukawa_vs_torsion_balance: lee_2020_yukawa_range ~ yukawa_point_mass\n  at alpha = 1 / 10, lambda_rg = 200",
                "compare yukawa_vs_torsion_balance: lee_2020_yukawa_range ~ yukawa_point_mass\n  at alpha = 1, lambda_rg = 3e26",
            );
    let src = format!(
            "{}\ndef r_g_lab = 1e-25 um\n",
            bridged.src.replace("theory yukawa_point_mass {", "theory yukawa_point_mass {\n  predict gravity.yukawa_range_limit_unit_strength = lambda_rg * r_g_lab")
        );
    let out = Case::new(&src).run();
    let f = &out["yukawa_vs_torsion_balance"];
    assert_eq!(class(f), "compared", "{:?}", f);
    assert_eq!(measure(f, "predicted"), q("30"));
    assert_eq!(
        f.bridge_id.as_deref(),
        Some("yukawa_point_mass.gravity.yukawa_range_limit_unit_strength")
    );
}

fn liv_residual() -> Q {
    q("-1.20") - q("-299/183")
}

fn with_tau(tau: &str) -> BTreeMap<String, Finding> {
    Case::new(LIV).edit("= 0.25 s", &format!("= {tau} s")).run()
}

#[test]
fn lorentz_violation_bounded_source_lag() {
    let r = liv_residual();
    assert_eq!(r, q("397/915"));
    let sigma2 = q("1/100");
    let range = |b: Q| {
        let near = (r.abs() - &b).max(q_zero());
        (
            &near * &near / &sigma2,
            (r.abs() + &b) * (r.abs() + &b) / &sigma2,
        )
    };

    let base = Case::new(LIV).run();
    let f = &base["grb_vs_liv"];
    assert_eq!(measure(f, "predicted"), q("-299/183"));
    assert_eq!(measure(f, "residual"), r);
    let (lo, hi) = range(q("1/2"));
    assert_eq!((measure(f, "chi2.lo"), measure(f, "chi2.hi")), (lo, hi));
    match &f.disposition {
        Disposition::Evaluated {
            outcome: Outcome::SystematicsLimited { limited_by, .. },
        } => assert_eq!(limited_by, &["grb_synthetic_lag.source_lag"]),
        other => panic!("{other:?}"),
    }

    let zero = &with_tau("0")["grb_vs_liv"];
    assert_eq!(class(zero), "conflict");
    assert_eq!(measure(zero, "chi2"), &r * &r / &sigma2);

    let small = &with_tau("0.01")["grb_vs_liv"];
    assert_eq!(conflict_kind(small), ConflictKind::DeclaredBudgetExceeded);
    let (lo, hi) = range(q("1/50"));
    assert_eq!(
        (measure(small, "chi2.lo"), measure(small, "chi2.hi")),
        (lo, hi)
    );

    let huge = &with_tau("25")["grb_vs_liv"];
    assert_eq!(class(huge), "systematics_limited");
    let (lo, hi) = range(q_int(50));
    assert_eq!(
        (measure(huge, "chi2.lo"), measure(huge, "chi2.hi")),
        (lo, hi)
    );

    let free = Case::new(LIV)
        .edit(
            "abs(delta) <= (1 + z_burst) * tau_src_max",
            "abs(delta) <= inf",
        )
        .run();
    assert_eq!(class(&free["grb_vs_liv"]), "non_identifiable");

    let tenfold = Case::new(LIV)
        .edit("E_QG = 1.22e19 GeV, H0", "E_QG = 1.22e20 GeV, H0")
        .run();
    assert_eq!(measure(&tenfold["grb_vs_liv"], "predicted"), q("-299/1830"));
    let equal = Case::new(LIV)
        .edit(
            "delay_prop(30 GeV, 0.1 GeV, z_burst)",
            "delay_prop(30 GeV, 30 GeV, z_burst)",
        )
        .run();
    assert_eq!(measure(&equal["grb_vs_liv"], "predicted"), q_zero());
}

#[test]
fn lamb_interval_is_exactly_zero() {
    let out = Case::new(LAMB).run();
    let f = &out["lamb_vs_dirac"];
    assert_eq!(conflict_kind(f), ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(measure(f, "predicted"), q_zero());
    assert_eq!(measure(f, "residual"), q("1057.845"));
    assert_eq!(
        measure(f, "chi2"),
        q("1057.845") * q("1057.845") / (q("0.009") * q("0.009"))
    );
    let wide = Case::new(LAMB).edit("+- 0.009 MHz", "+- 300 MHz").run();
    assert_eq!(class(&wide["lamb_vs_dirac"]), "compared");
}

#[test]
fn sn_selection_order_and_bias_stack() {
    let out = Case::new(SN).run();
    let f = &out["sn_vs_lcdm"];
    assert_eq!(measure(f, "n_selected"), q_int(7));
    assert_eq!(
        blocked(f),
        (
            RefusalReason::UnconsumedBias,
            Some("sn_mag.select".to_string())
        )
    );
    assert_eq!(
        f.active_biases,
        [
            "sn_mag.transform",
            "sn_mag.shared.zp_cal",
            "sn_mag.host_dust",
            "sn_mag.noise",
            "sn_mag.select"
        ]
    );

    let moved = Case::new(SN)
        .edit("  transform x => x - 0.012 mag\n", "")
        .edit(
            "  select truncate observed x < 24.5 mag\n",
            "  select truncate observed x < 24.5 mag\n  transform x => x - 0.012 mag\n",
        )
        .run();
    let m = &moved["sn_vs_lcdm"];
    assert_eq!(measure(m, "n_selected"), q_int(6));
    assert_eq!(blocked(m).1.as_deref(), Some("sn_mag.select"));
    assert_eq!(
        m.active_biases.last().map(String::as_str),
        Some("sn_mag.transform")
    );

    let shifted = Case::new(SN).edit("x - 0.012 mag", "x + 0.300 mag").run();
    assert_eq!(measure(&shifted["sn_vs_lcdm"], "n_selected"), q_int(4));

    let untruncated = Case::new(SN)
        .edit("  select truncate observed x < 24.5 mag\n", "")
        .run();
    let u = &untruncated["sn_vs_lcdm"];
    assert_eq!(class(u), "compared", "{:?}", u.disposition);
    assert!(measure(u, "chi2.hi") < q_one());

    let unwired = Case::new(SN)
            .edit("  select truncate observed x < 24.5 mag\n", "")
            .edit(
                "  predict photometry.peak_mag_b(z) = M + 5 * log10((1 + z) * c * I_flat(z, Omega_m) / (H0 * 10 pc))\n",
                "",
            )
            .edit("sn_mag ~ lcdm_mag.photometry.peak_mag_b", "sn_mag ~ lcdm_mag")
            .run();
    assert_eq!(
        blocked(&unwired["sn_vs_lcdm"]).0,
        RefusalReason::MissingBridge
    );
}

#[test]
fn rotation_curve_beam_smearing_vertices() {
    let out = Case::new(ROTATION).run();
    for (name, lo, hi, cls) in [
        ("ngc3198_baryons", "1782.13494", "1825.49071", "conflict"),
        ("ngc3198_mond", "0.617534", "3.345253", "compared"),
        ("ngc3198_nfw", "0.474975", "1.730674", "compared"),
    ] {
        let f = &out[name];
        assert_eq!(class(f), cls, "{name}: {:?}", f.disposition);
        assert_eq!(measure(f, "n_selected"), q_int(7));
        let tol = q("1e-5");
        let (l, h) = (measure(f, "chi2.lo"), measure(f, "chi2.hi"));
        assert!(
            (&l - q(lo)).abs() < tol && (&h - q(hi)).abs() < tol,
            "{name}: [{l}, {h}]"
        );
        assert_canonical(f);
    }
    let latent = Case::new(ROTATION)
        .edit("select mask covariate", "select truncate latent")
        .run();
    assert_eq!(
        blocked(&latent["ngc3198_baryons"]).1.as_deref(),
        Some("ngc3198_vlos.select")
    );
    let missing = Case::new(ROTATION).without("ngc3198.table.json").run();
    for name in ["ngc3198_baryons", "ngc3198_mond", "ngc3198_nfw"] {
        assert_eq!(
            blocked(&missing[name]),
            (RefusalReason::MissingAsset, Some("ngc3198".to_string()))
        );
    }
}

const TOY: &str = "import std.statistics

assumption stat.toy_gaussian : StatisticalModel

role demo.x : Dimensionless
measurement toy : demo.x as Dimensionless {
  value 0
  noise gaussian(sigma = 1) assuming stat.toy_gaussian
}

theory toy_model {
  theta : Dimensionless
  predict demo.x = theta
}

compare toy_vs_model : toy ~ toy_model.demo.x
  at     theta = 0
  accept chi2 <= 1000
  by bounded_gaussian
";

fn unassessed(f: &Finding) {
    assert_eq!(class(f), "unassessed", "{:?}", f.disposition);
    assert!(matches!(f.execution, ExecutionState::Failed { .. }));
}

#[test]
fn select_before_value_is_refused_without_panicking() {
    let out = Case::new(TOY)
        .edit(
            "  value 0\n",
            "  select truncate observed x < 1\n  value 0\n",
        )
        .run();
    unassessed(&out["toy_vs_model"]);
    let masked = Case::new(TOY)
        .edit("  value 0\n", "  select mask covariate 1 > 0\n  value 0\n")
        .run();
    assert_eq!(class(&masked["toy_vs_model"]), "compared");
}

#[test]
fn scalar_mask_with_a_false_constant_predicate_drops_the_row() {
    let out = Case::new(TOY)
        .edit("  value 0\n", "  value 0\n  select mask covariate 0 > 1\n")
        .run();
    unassessed(&out["toy_vs_model"]);
}

#[test]
fn scalar_with_a_non_unit_covariance_is_an_axis_mismatch() {
    let axes = DATA[0].1;
    for entries in [
        serde_json::json!([]),
        serde_json::json!([["1", "0"], ["0", "1"]]),
    ] {
        let labels: Vec<String> = (0..entries.as_array().unwrap().len())
            .map(|i| format!("r{i}"))
            .collect();
        let matrix = serde_json::to_vec_pretty(&serde_json::json!({
            "schema_version": "plumb.matrix/v1",
            "id": "toy_cov",
            "axis_manifest_sha256": sha(axes),
            "labels": labels,
            "includes": [],
            "entries": entries,
        }))
        .unwrap();
        let src = Case::new(TOY)
                .edit(
                    "measurement toy",
                    "artifact desi_axes : Axes from \"data/desi_bao.axes.json\" rows 13\n\nartifact toy_cov : Matrix from \"data/toy_cov.json\" axes desi_axes\n\nmeasurement toy",
                )
                .edit("gaussian(sigma = 1)", "gaussian(cov = toy_cov)")
                .blob("data/toy_cov.json", matrix);
        let out = src.run();
        assert_eq!(
            blocked(&out["toy_vs_model"]),
            (RefusalReason::AxisMismatch, Some("toy_cov".to_string()))
        );
    }
}

#[test]
fn fair_sampling_is_recognised_by_kind_not_name() {
    let renamed = Case::new(BELL)
        .edit_all("stat.fair_sampling", "stat.my_sampling")
        .run();
    assert_eq!(
        blocked(&renamed["weihs_naive"]),
        (
            RefusalReason::UnconsumedBias,
            Some("weihs_1998.select".to_string())
        )
    );
    let fair = &renamed["weihs_fair_sampling"];
    assert_eq!(conflict_kind(fair), ConflictKind::DeclaredBudgetExceeded);
    assert_eq!(measure(fair, "excess"), q("73/2"));

    let calibration = Case::new(BELL)
        .edit(
            "  stat.fair_sampling \"",
            "}\nassumptions CalibrationAndInstrument {\n  stat.fair_sampling \"",
        )
        .run();
    assert_eq!(
        blocked(&calibration["weihs_fair_sampling"]),
        (
            RefusalReason::UnconsumedBias,
            Some("weihs_1998.select".to_string())
        )
    );

    let restated = Case::new(BELL)
        .edit(
            "  assuming stat.fair_sampling\n  accept excess",
            "  assuming stat.gaussian_chsh\n  accept excess",
        )
        .run();
    assert_eq!(
        blocked(&restated["weihs_fair_sampling"]).0,
        RefusalReason::UnconsumedBias
    );
}

#[test]
fn postselected_bound_requires_the_larsson_bound() {
    let naive = Case::new(BELL)
        .edit(
            "chsh_bound(local_hidden_variables.chsh_max_postselected(eta_weihs))",
            "chsh_bound(local_hidden_variables.chsh_max)",
        )
        .run();
    assert_eq!(
        blocked(&naive["weihs_efficiency_aware"]),
        (
            RefusalReason::UnconsumedBias,
            Some("weihs_1998.select".to_string())
        )
    );
    let out = with_eta("2");
    assert_eq!(
        blocked(&out["weihs_efficiency_aware"]),
        (
            RefusalReason::DomainViolation,
            Some("weihs_1998.select".to_string())
        )
    );
    let opaque = Case::new(BELL)
        .edit(
            "select truncate latent coincidence(efficiency = eta_weihs)",
            "select truncate latent x > 0",
        )
        .run();
    assert_eq!(
        blocked(&opaque["weihs_efficiency_aware"]).0,
        RefusalReason::UnconsumedBias
    );
}

#[test]
fn gaussian_bound_refuses_bad_sigma_and_unconsumed_systematics() {
    for sigma in ["0", "-0.02"] {
        let out = Case::new(BELL)
            .edit("+- 0.02", &format!("+- {sigma}"))
            .run();
        assert_eq!(
            blocked(&out["weihs_fair_sampling"]).0,
            RefusalReason::NonPositiveDefiniteCovariance
        );
    }
    let drift = Case::new(BELL)
        .edit(
            "2.73 +- 0.02 {\n",
            "2.73 +- 0.02 {\n  bounded drift : abs(delta) <= 0.01 along ones\n",
        )
        .run();
    for name in ["weihs_fair_sampling", "weihs_efficiency_aware"] {
        assert_eq!(
            blocked(&drift[name]),
            (
                RefusalReason::UnconsumedBias,
                Some("weihs_1998.drift".to_string())
            )
        );
    }
}

#[test]
fn published_null_inside_the_tested_bound_is_not_rejected() {
    let out = Case::new(BELL)
        .edit_all(
            "hensen_2015 ~ chsh_bound(local_hidden_variables.chsh_max)",
            "hensen_2015 ~ chsh_bound(4)",
        )
        .run();
    assert_eq!(
        class(&out["hensen_excludes_local_at_5pct"]),
        "compared",
        "{:?}",
        out["hensen_excludes_local_at_5pct"].disposition
    );
    assert_eq!(
        measure(&out["hensen_excludes_local_at_5pct"], "bound"),
        q_int(4)
    );
}

#[test]
fn joint_shared_nuisance_is_one_cross_covariance() {
    let out = Case::new(JOINT)
            .edit(
                "\nmeasurement anchor_1",
                "\nassumption calibration.common_offset : CalibrationAndInstrument\n\nnuisance common_offset : Dimensionless ~ gaussian(sigma = 1)\n  assuming calibration.common_offset\n\nmeasurement anchor_1",
            )
            .edit_all(
                "+- 1 / 10\n  assuming stat.independent_gaussian_anchors",
                "+- 1 / 10 {\n  assuming stat.independent_gaussian_anchors\n  shared common_offset along ones\n}",
            )
            .run();
    let joint = &out["joint_anchors"];
    assert_eq!(
        measure(joint, "chi2"),
        q_int(200),
        "{:?}",
        joint.disposition
    );
    assert_eq!(measure(&out["anchor_1_alone"], "chi2"), q_zero());
}

#[test]
fn valid_when_premises_are_evaluated() {
    let out = Case::new(DESI).run();
    assert_eq!(class(&out["desi_with_cdm"]), "compared");
    for premise in [
        "0 == 1",
        "1 < 0",
        "abs(predicted / fiducial - 1) <= 0.000001",
    ] {
        let out = Case::new(DESI)
            .edit("abs(predicted / fiducial - 1) <= 0.1", premise)
            .run();
        assert_eq!(
            blocked(&out["desi_with_cdm"]),
            (RefusalReason::DomainViolation, Some("desi_bao".to_string())),
            "{premise}"
        );
    }
    let out = Case::new(DESI)
        .edit("abs(predicted / fiducial - 1) <= 0.1", "0 == 1")
        .run();
    assert_eq!(
        blocked(&out["desi_vs_synthetic_template"]).0,
        RefusalReason::DomainViolation
    );
}

#[test]
fn bounded_systematic_is_propagated_through_a_later_transform() {
    let out = Case::new(TOY)
        .edit(
            "  value 0\n",
            "  value 1\n  bounded lag : abs(delta) <= 1 along ones\n  transform x => 10 * x\n",
        )
        .run();
    let f = &out["toy_vs_model"];
    assert_eq!(measure(f, "residual"), q_int(10));
    assert_eq!(
        (measure(f, "chi2.lo"), measure(f, "chi2.hi")),
        (q_zero(), q_int(400))
    );
    let curved = Case::new(TOY)
        .edit(
            "  value 0\n",
            "  value 1\n  bounded lag : abs(delta) <= 1 along ones\n  transform x => x * x\n",
        )
        .run();
    unassessed(&curved["toy_vs_model"]);
}

#[test]
fn nested_integrals_keep_the_outer_binder() {
    let out = Case::new(TOY)
        .edit(
            "  value 0\n",
            "  value integral(u in range(0, 1), integral(v in range(0, 1), u))\n",
        )
        .edit("\ntheory toy_model {", "\ndef u = 2\n\ntheory toy_model {")
        .run();
    assert_eq!(measure(&out["toy_vs_model"], "residual"), q("1/2"));
}

#[test]
fn missing_table_read_by_a_bridge_arm_is_a_missing_asset() {
    let src = Case::new(DESI)
        .edit(" valid when abs(predicted / fiducial - 1) <= 0.1", "")
        .edit(
            "    bao.d_m_over_r_d(z) = c * I_flat(z, Omega_m) / (H0 * r_d)",
            "    bao.d_m_over_r_d(z) = dm_template",
        )
        .edit(
            "\ntheory flat_flrw_free_ruler {",
            "\ndef dm_template = desi_lcdm_template[\"value\"]\n\ntheory flat_flrw_free_ruler {",
        );
    let out = src.clone().without("desi_bao.template.json").run();
    assert_eq!(
        blocked(&out["desi_with_cdm"]),
        (
            RefusalReason::MissingAsset,
            Some("desi_lcdm_template".to_string())
        )
    );
}

#[test]
fn every_accept_clause_must_hold() {
    let both = Case::new(JOINT)
        .edit(
            "  at theta = 0\n  accept chi2 <= 9\n",
            "  at theta = 0\n  accept chi2 <= 9\n  accept chi2 >= 1\n",
        )
        .run();
    assert_eq!(
        conflict_kind(&both["anchor_1_alone"]),
        ConflictKind::DeclaredBudgetExceeded
    );
    let consistent = Case::new(JOINT)
        .edit(
            "  at theta = 0\n  accept chi2 <= 9\n",
            "  at theta = 0\n  accept chi2 <= 9\n  accept chi2 >= 0\n",
        )
        .run();
    assert_eq!(class(&consistent["anchor_1_alone"]), "compared");
}

#[test]
fn observable_models_must_share_shape_dimension_and_axes() {
    let src = "import std.statistics

assumption stat.toy_gaussian : StatisticalModel

role demo.t : s
measurement lag_s : demo.t as s {
  value 1 s
  noise gaussian(sigma = 1 s) assuming stat.toy_gaussian
}

prediction lag_m : demo.t as m {
  value 1 m
}

compare seconds_vs_metres : lag_s ~ joint(lag_m)
  by gaussian_ldlt
";
    // The elaborator flags this pair too; the kernel must refuse it on its own.
    let out = Case::new(src).run_lenient();
    assert_eq!(
        blocked(&out["seconds_vs_metres"]).0,
        RefusalReason::AxisMismatch
    );

    let mut axes = data("desi_bao.axes.json");
    axes["id"] = serde_json::Value::String("desi_bao_shifted".to_string());
    axes["items"][0]["coordinate"] = serde_json::Value::String("z=0.300".to_string());
    let ax_bytes = serde_json::to_vec_pretty(&axes).unwrap();
    let mut template = data("desi_bao.template.json");
    template["axis_manifest_sha256"] = serde_json::Value::String(sha(&ax_bytes));
    let t_bytes = serde_json::to_vec_pretty(&template).unwrap();
    let src = format!(
        "{DESI}\nartifact shifted_axes : Axes from \"data/shifted.axes.json\" rows 13\n\nartifact shifted_template : Table from \"data/shifted.template.json\" axes shifted_axes rows 13\n\nprediction shifted_lcdm : Vector[shifted_axes, Dimensionless] {{\n  value shifted_template[\"value\"]\n  derived from benchmark.synthetic_flat_lcdm_template\n  conditioned on fiducial_lcdm_template requires ontology.cold_dark_matter, regime.template_near_fiducial\n}}\n\ncompare desi_vs_shifted : desi_bao ~ shifted_lcdm\n  by gaussian_ldlt\n"
    );
    let out = Case::new(&src)
        .blob("data/shifted.axes.json", ax_bytes)
        .blob("data/shifted.template.json", t_bytes)
        .run();
    assert_eq!(
        blocked(&out["desi_vs_shifted"]).0,
        RefusalReason::AxisMismatch
    );
}

const STACK: &str = "import std.statistics

assumption stat.g    : StatisticalModel
assumption calib.zp  : CalibrationAndInstrument
assumption calib.sys : CalibrationAndInstrument

nuisance zp : mag ~ gaussian(sigma = 0.3 mag)
  assuming calib.zp

bounded sys : abs(delta) <= 0.2 mag
  assuming calib.sys

role demo.m : mag
measurement obs_a : demo.m as mag {
  value 10 mag
  shared zp along ones
  shared sys along ones
  noise gaussian(sigma = 0.3 mag) assuming stat.g
}

measurement obs_b : demo.m as mag {
  value 9.5 mag
  shared zp along ones
  shared sys along ones
  noise gaussian(sigma = 0.4 mag) assuming stat.g
}

role demo.d : mag
measurement stacked : demo.d as mag {
  value obs_a - obs_b
}

theory offset {
  mu : mag
  predict demo.d = mu
}

compare stacked_check : stacked ~ offset.demo.d
  at     mu = 0.25 mag
  accept chi2 <= 4
  by bounded_gaussian
";

fn exact_chi2(f: &Finding) -> Q {
    assert!(
        !f.measures.contains_key("chi2.lo"),
        "`{}` is systematics-limited: {:?}",
        f.obligation_id,
        f.measures
    );
    measure(f, "chi2")
}

#[test]
fn stacked_difference_cancels_shared_nuisance_and_bounded_systematic_exactly() {
    let out = Case::new(STACK).run();
    let f = &out["stacked_check"];
    assert_eq!(class(f), "compared", "{f:?}");
    // Only the independent statistical noise survives: 0.25^2 / (0.3^2 + 0.4^2).
    assert_eq!(exact_chi2(f), q("1/4"));
    for id in ["calib.zp", "calib.sys", "stat.g"] {
        assert!(f.assumptions.contains(id), "ledger lost `{id}`");
    }

    let conflict = Case::new(STACK)
        .edit("  at     mu = 0.25 mag", "  at     mu = 2.5 mag")
        .run();
    assert_eq!(
        conflict_kind(&conflict["stacked_check"]),
        ConflictKind::DeclaredBudgetExceeded
    );
}

#[test]
fn stacked_sum_adds_shared_terms_coherently() {
    let out = Case::new(STACK)
        .edit("  value obs_a - obs_b", "  value obs_a + obs_b")
        .edit("  at     mu = 0.25 mag", "  at     mu = 19 mag")
        .run();
    let f = &out["stacked_check"];
    // Variance 0.3^2 + 0.4^2 + (2 * 0.3)^2 = 0.61; residual 0.5 shifted by 2 * delta, |delta| <= 0.2.
    assert_eq!(measure(f, "chi2.hi"), q("81/61"));
    assert_eq!(measure(f, "chi2.lo"), q("1/61"));
    for id in ["calib.zp", "calib.sys", "stat.g"] {
        assert!(f.assumptions.contains(id), "ledger lost `{id}`");
    }
}

#[test]
fn repeated_references_to_one_input_share_one_noise_draw() {
    let out = Case::new(STACK)
        .edit("  value obs_a - obs_b", "  value 2 * obs_a - obs_a / 2")
        .edit("  at     mu = 0.25 mag", "  at     mu = 14 mag")
        .run();
    let f = &out["stacked_check"];
    // Weight 3/2 on one draw of obs_a: residual 1, variance (3/2)^2 * (0.3^2 + 0.3^2), box 3/2 * 0.2.
    assert_eq!(measure(f, "chi2.hi"), q("1.3") * q("1.3") / q("0.405"));
    assert_eq!(measure(f, "chi2.lo"), q("0.7") * q("0.7") / q("0.405"));
}

#[test]
fn stacked_inputs_convert_units_and_broadcast_scalars() {
    let src = "import std.statistics
assumption stat.g : StatisticalModel
role demo.l : m
measurement metres : demo.l as m {
  value 1500 m
  noise gaussian(sigma = 300 m) assuming stat.g
}
measurement kilometres : demo.l as km {
  value metres + 0.5 km
}
theory length {
  ell : km
  predict demo.l = ell
}
compare km_check : kilometres ~ length.demo.l
  at     ell = 1.7 km
  accept chi2 <= 4
  by gaussian_ldlt
";
    let out = Case::new(src).run();
    // (2 - 1.7)^2 / 0.3^2 in kilometres.
    assert_eq!(exact_chi2(&out["km_check"]), q("1"));
}

#[test]
fn nonlinear_stacking_refuses_noisy_inputs_and_evaluates_exact_ones() {
    let src = "import std.statistics
assumption stat.g : StatisticalModel
role demo.x : Dimensionless
measurement noisy : demo.x as Dimensionless {
  value 3
  noise gaussian(sigma = 1) assuming stat.g
}
prediction exact_input : demo.x as Dimensionless {
  value 3
  derived from benchmark.toy
}
role demo.y : Dimensionless
measurement squared : demo.y as Dimensionless {
  value 9
  noise gaussian(sigma = 1) assuming stat.g
}
prediction squared_noisy : demo.y as Dimensionless {
  value noisy * noisy
  derived from noisy
}
prediction squared_exact : demo.y as Dimensionless {
  value exact_input * exact_input
  derived from exact_input
}
compare via_noisy : squared ~ squared_noisy
  by gaussian_ldlt
compare via_exact : squared ~ squared_exact
  by gaussian_ldlt
";
    let out = Case::new(src).run();
    assert_eq!(
        blocked(&out["via_noisy"]),
        (
            RefusalReason::DomainViolation,
            Some("squared_noisy".to_string())
        )
    );
    assert_eq!(exact_chi2(&out["via_exact"]), q("0"));
}

#[test]
fn observable_models_subtract_their_shared_systematics() {
    let src = STACK.replace(
            "compare stacked_check",
            "compare pair : obs_a ~ obs_b\n  accept chi2 <= 4\n  by bounded_gaussian\n\ncompare stacked_check",
        );
    let out = Case::new(&src).run();
    let f = &out["pair"];
    assert_eq!(class(f), "compared", "{f:?}");
    // Both shared terms cancel: 0.5^2 / (0.3^2 + 0.4^2).
    assert_eq!(exact_chi2(f), q("1"));
    for id in ["calib.zp", "calib.sys", "stat.g"] {
        assert!(f.assumptions.contains(id), "ledger lost `{id}`");
    }

    let tight = Case::new(&src.replace(
        "compare pair : obs_a ~ obs_b\n  accept chi2 <= 4",
        "compare pair : obs_a ~ obs_b\n  accept chi2 <= 1/2",
    ))
    .run();
    assert_eq!(
        conflict_kind(&tight["pair"]),
        ConflictKind::DeclaredBudgetExceeded
    );

    // A response of 2 on the model leaves -0.3 of zp and -1 of sys after the subtraction.
    let lopsided = Case::new(&src.replacen(
        "  value 9.5 mag\n  shared zp along ones\n  shared sys along ones",
        "  value 9.5 mag\n  shared zp along 2\n  shared sys along 2",
        1,
    ))
    .run();
    let f = &lopsided["pair"];
    assert_eq!(measure(f, "chi2.hi"), q("0.49") / q("0.34"));
    assert_eq!(measure(f, "chi2.lo"), q("0.09") / q("0.34"));
}

#[test]
fn model_side_reading_the_observation_is_circular() {
    let at_binding = Case::new(STACK)
        .edit("  at     mu = 0.25 mag", "  at     mu = stacked")
        .run_lenient();
    assert_eq!(
        blocked(&at_binding["stacked_check"]).0,
        RefusalReason::CircularCalibration
    );
    let self_model = STACK.replace(
        "compare stacked_check",
        "compare against_input : obs_a ~ stacked\n  by gaussian_ldlt\n\ncompare stacked_check",
    );
    let out = Case::new(&self_model).run_lenient();
    assert_eq!(
        blocked(&out["against_input"]).0,
        RefusalReason::CircularCalibration
    );

    let echo = format!(
        "{DESI}\nprediction desi_echo : Vector[desi_axes, Dimensionless] {{\n  value desi_values[\"value\"]\n  derived from benchmark.echo\n  conditioned on fiducial_lcdm_template requires ontology.cold_dark_matter, regime.template_near_fiducial\n}}\n\ncompare desi_vs_echo : desi_bao ~ desi_echo\n  by gaussian_ldlt\n"
    );
    let out = Case::new(&echo).run();
    assert_eq!(
        blocked(&out["desi_vs_echo"]).0,
        RefusalReason::CircularCalibration
    );
    // A shared axis manifest is not shared data.
    assert_eq!(class(&out["desi_with_cdm"]), "compared");
    assert_eq!(class(&out["desi_vs_synthetic_template"]), "compared");
}

#[test]
fn joint_observations_must_not_alias_primitive_data() {
    let derived = JOINT.replace(
            "compare joint_anchors",
            "measurement anchor_3 : statistics.shared_mean {\n  value anchor_1 + 0\n}\n\ncompare aliased_anchors : anchor_1, anchor_3 ~ shared_mean\n  at     theta = 1\n  by gaussian_ldlt\n\ncompare joint_anchors",
        );
    let out = Case::new(&derived).run();
    assert_eq!(
        blocked(&out["aliased_anchors"]).0,
        RefusalReason::UnknownDatasetDependence
    );
    assert_eq!(
        conflict_kind(&out["joint_anchors"]),
        ConflictKind::DeclaredBudgetExceeded
    );

    let copy = format!(
        "{DESI}\ninference desi_copy : Vector[desi_axes, Dimensionless] {{\n  value desi_values[\"value\"]\n  noise gaussian(cov = desi_cov) assuming stat.gaussian_compressed\n  conditioned on fiducial_lcdm_template requires ontology.cold_dark_matter, regime.template_near_fiducial\n}}\n\ncompare desi_twice : desi_bao, desi_copy ~ flat_lcdm_conditioned\n  at     H0 = 69.03 km/s/Mpc, r_d = 147.09 Mpc, Omega_m = 0.2975\n  by gaussian_ldlt\n"
    );
    let out = Case::new(&copy).run();
    assert_eq!(
        blocked(&out["desi_twice"]).0,
        RefusalReason::UnknownDatasetDependence
    );
}

#[test]
fn runaway_evaluations_return_cleanly_on_a_small_stack() {
    let mut deep = String::from("def d0 = 1\n");
    for k in 1..63 {
        let mut e = format!("d{}", k - 1);
        for _ in 0..60 {
            e = format!("({e} + 0)");
        }
        deep.push_str(&format!("def d{k} = {e}\n"));
    }
    let mut doubling = String::from("def a0 = 1\n");
    for k in 1..61 {
        doubling.push_str(&format!("def a{k} = a{} + a{}\n", k - 1, k - 1));
    }
    let cases = [
        Case::new(TOY).edit("  value 0\n", "  value d62\n").edit(
            "\ntheory toy_model {",
            &format!("\n{deep}\ntheory toy_model {{"),
        ),
        Case::new(TOY)
            .edit(
                "  value 0\n",
                "  value integral(u in range(0, 1), a60 * u)\n",
            )
            .edit(
                "\ntheory toy_model {",
                &format!("\n{doubling}\ntheory toy_model {{"),
            ),
        Case::new(TOY).edit("  value 0\n", "  value exp(1000000000)\n"),
    ];
    let handle = std::thread::Builder::new()
        .stack_size(2 << 20)
        .spawn(move || {
            cases
                .iter()
                .map(|c| class(&c.run()["toy_vs_model"]))
                .collect::<Vec<_>>()
        })
        .unwrap();
    assert_eq!(handle.join().unwrap(), ["unassessed"; 3]);
    assert!(parse_coordinate("z=1Mpc^2000000000").is_err());
    assert!(Real::int(1_000_000_000).exp().is_none());
}

const SN_LEAVES: &str = "import std.statistics
import std.astronomy.photometry

assumption stat.g : StatisticalModel

artifact sn_axes  : Axes  from \"data/sn.axes.json\"  rows 8
artifact sn_table : Table from \"data/sn.table.json\" axes sn_axes  rows 8

";

fn sn_case(body: &str) -> Case {
    Case::new(&format!("{SN_LEAVES}\n{body}"))
}

pub(super) fn resolved_expr(text: &str, params: &str, members: &str) -> Expr {
    let source = SourceFile::new(
        "expression.plumb",
        format!("theory fixture {{\n{members}\ndef body({params}) = {text}\n}}"),
    );
    let (mut program, diagnostics) =
        plumb::syntax::resolve::resolve_modules(&[plumb::syntax::parser::parse(&source).module]);
    assert!(diagnostics.is_empty(), "{diagnostics:?}");
    program
        .theories
        .remove("fixture")
        .unwrap()
        .defs
        .remove("body")
        .unwrap()
        .body
}

#[test]
fn independent_rows_share_calls_and_integral_prefixes() {
    let program = empty_program();
    let ctx = Ctx::new(&program);
    let unit = UnitScale::one();
    let body = resolved_expr(
        "integral(t in range(0,z), omega / (1+t))",
        "z : Dimensionless, omega : Dimensionless",
        "",
    );
    let eval = |index, z, omega| {
        let row = RowCtx {
            index: Some(index),
            id: None,
            role: Some(format!("row{index}")),
            coords: Vec::new(),
        };
        let ev = Ev::root(&ctx, Some(&row), &unit);
        let vals = vec![
            ("z".into(), V::new(Real::int(z))),
            ("omega".into(), V::new(Real::int(omega))),
        ];
        ev.eval_bound(&body, "distance", vals.into_iter().collect())
            .unwrap()
            .into_real()
            .unwrap()
            .iv()
    };
    let first = eval(0, 1, 1);
    let steps = ctx.steps.get();
    assert_eq!(eval(1, 1, 1), first);
    assert_eq!(ctx.steps.get(), steps);
    let second = eval(2, 2, 1);
    let reference = Interval::from_int(3).ln().unwrap();
    assert!(second.lo <= reference.lo && reference.hi <= second.hi);
    assert_eq!(ctx.integrals.borrow().len(), 1);
    assert_eq!(ctx.integrals.borrow().values().next().unwrap().len(), 2);
    let changed = eval(3, 2, 2);
    assert!(changed.lo > second.hi);
    assert_eq!(ctx.integrals.borrow().len(), 2);
}

#[test]
fn quadrature_cache_is_keyed_by_row() {
    let src = "measurement lookback : Vector[sn_axes, mag] {
  value integral(t in range(0, 1), sn_table[\"z\"] / (1 + t)) * 1 mag
  noise gaussian(sigma = 0.001 mag) assuming stat.g
}

theory level {
  M : mag
  k
  predict photometry.peak_mag_b(z) = k * z * ln(2) * 1 mag
}

compare lookback_check : lookback ~ level.photometry.peak_mag_b
  at     M = 0 mag, k = 1
  accept chi2 <= 1/1000000
  by gaussian_ldlt
";
    let out = sn_case(src).run();
    let f = &out["lookback_check"];
    assert_eq!(class(f), "compared", "{f:?}");
    assert!(measure(f, "chi2.hi") < q("1/1000000"), "{:?}", f.measures);

    let out = sn_case(&src.replace("k = 1", "k = 2")).run();
    let f = &out["lookback_check"];
    assert_eq!(class(f), "conflict", "{f:?}");
    let expected: f64 = data("sn.table.json")["rows"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            let z: f64 = row["values"]["z"].as_str().unwrap().parse().unwrap();
            (z * std::f64::consts::LN_2 / 0.001).powi(2)
        })
        .sum();
    for key in ["chi2.lo", "chi2.hi"] {
        let got = measure(f, key).to_f64().unwrap();
        assert!(
            (got - expected).abs() <= expected * 1e-9,
            "{key}: {got} vs {expected}"
        );
    }
}

#[test]
fn transformed_values_are_data_leaves() {
    let out = sn_case(
        "measurement direct : Vector[sn_axes, mag] {
  value sn_table[\"m_B\"]
  noise gaussian(sigma = 0.1 mag) assuming stat.g
}

measurement shifted : Vector[sn_axes, mag] {
  value 0 mag
  transform x => x + sn_table[\"m_B\"]
  noise gaussian(sigma = 0.1 mag) assuming stat.g
}

theory level {
  M : mag
  k
  predict photometry.peak_mag_b = M
}

compare joint_reads : direct, shifted ~ level
  at     M = 23 mag, k = 1
  accept chi2 <= 1000000
  by gaussian_ldlt
",
    )
    .run();
    assert_eq!(
        blocked(&out["joint_reads"]).0,
        RefusalReason::UnknownDatasetDependence
    );
}

#[test]
fn stacking_two_inputs_that_read_one_column_is_aliasing() {
    let out = sn_case(
        "measurement twin_a : Vector[sn_axes, mag] {
  value sn_table[\"m_B\"]
  noise gaussian(sigma = 0.1 mag) assuming stat.g
}

measurement twin_b : Vector[sn_axes, mag] {
  value sn_table[\"m_B\"]
  noise gaussian(sigma = 0.1 mag) assuming stat.g
}

measurement summed : Vector[sn_axes, mag] {
  value twin_a + twin_b
}

measurement rescaled : Vector[sn_axes, mag] {
  value 2 * twin_a - twin_a / 2
}

theory level {
  M : mag
  k
  predict photometry.peak_mag_b = M
}

compare summed_check : summed ~ level.photometry.peak_mag_b
  at     M = 46 mag, k = 1
  accept chi2 <= 1000000000000
  by gaussian_ldlt

compare rescaled_check : rescaled ~ level.photometry.peak_mag_b
  at     M = 35 mag, k = 1
  accept chi2 <= 1000000000000
  by gaussian_ldlt
",
    )
    .run();
    let (reason, _) = blocked(&out["summed_check"]);
    assert_eq!(reason, RefusalReason::UnknownDatasetDependence);
    assert_eq!(class(&out["rescaled_check"]), "compared");
}

#[test]
fn unused_theory_defs_are_not_the_model_side() {
    let src = "measurement direct : Vector[sn_axes, mag] {
  value sn_table[\"m_B\"]
  noise gaussian(sigma = 0.1 mag) assuming stat.g
}

theory leaky {
  M : mag
  def leak = sn_table[\"m_B\"]
  predict photometry.peak_mag_b = M
}

compare leaky_check : direct ~ leaky
  at     M = 23 mag
  accept chi2 <= 1000000000
  by consistency_graph
";
    let out = sn_case(src).run();
    assert_ne!(
        class(&out["leaky_check"]),
        "blocked",
        "{:?}",
        out["leaky_check"]
    );
    let out = sn_case(&src.replace(
        "predict photometry.peak_mag_b = M",
        "predict photometry.peak_mag_b = leak",
    ))
    .run();
    assert_eq!(
        blocked(&out["leaky_check"]).0,
        RefusalReason::CircularCalibration
    );
}

#[test]
fn shared_bounded_systematics_pool_in_si_across_units() {
    let src = "import std.statistics

assumption stat.g   : StatisticalModel
assumption calib.off : CalibrationAndInstrument

bounded off : abs(delta) <= 1 km
  assuming calib.off

role demo.offset : km
measurement far : demo.offset as km {
  value 0.5 km
  shared off along ones
  noise gaussian(sigma = 1 km) assuming stat.g
}

measurement near : demo.offset as m {
  value 500 m
  shared off along ones
  noise gaussian(sigma = 1000 m) assuming stat.g
}

theory zero {
  d : km
  predict demo.offset = d
}

compare offsets : far, near ~ zero
  at     d = 0 km
  accept chi2 <= 4
  by bounded_gaussian
";
    let out = Case::new(src).run();
    let f = &out["offsets"];
    assert_eq!(measure(f, "chi2.lo"), q("0"), "{f:?}");
    assert_eq!(measure(f, "chi2.hi"), q("9/2"), "{f:?}");
}

#[test]
fn stacked_inputs_carry_their_validity_premises() {
    let src = TOY
            .replace(
                "role demo.x : Dimensionless\nmeasurement toy : demo.x as Dimensionless {\n  value 0\n  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n}\n",
                "assumption regime.base : RegimeApproximation\n\nrole demo.x : Dimensionless\ninference base : demo.x as Dimensionless {\n  value 0\n  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n  conditioned on base_fit requires regime.base valid when 0 < 1\n}\n\ninference toy : demo.x as Dimensionless {\n  value base\n}\n",
            )
            .replace("  theta : Dimensionless\n", "  theta : Dimensionless\n  assume regime.base\n");
    let out = Case::new(&src).run();
    assert_eq!(class(&out["toy_vs_model"]), "compared");
    for method in ["bounded_gaussian", "consistency_graph"] {
        let out = Case::new(
            &src.replace("valid when 0 < 1", "valid when 1 < 0")
                .replace("bounded_gaussian", method),
        )
        .run();
        assert_eq!(
            blocked(&out["toy_vs_model"]),
            (RefusalReason::DomainViolation, Some("base".to_string())),
            "{method}"
        );
    }
}

#[test]
fn scalar_masks_only_skip_covariates_outside_the_record() {
    let toy = format!(
        "{TOY}\nartifact sn_axes  : Axes  from \"data/sn.axes.json\"  rows 8\nartifact sn_table : Table from \"data/sn.table.json\" axes sn_axes  rows 8\n"
    );
    let outside = Case::new(&toy)
        .edit(
            "  value 0\n",
            "  value 0\n  select mask covariate sn_table[\"z\"] > 1\n",
        )
        .run();
    assert_eq!(class(&outside["toy_vs_model"]), "compared");
    let undefined = Case::new(TOY)
        .edit(
            "  value 0\n",
            "  value 0\n  select mask covariate 1 / 0 > 0\n",
        )
        .run();
    assert_eq!(
        blocked(&undefined["toy_vs_model"]),
        (RefusalReason::DomainViolation, None)
    );
}

const PREMISED: &str = "assumption regime.base : RegimeApproximation\n\nrole demo.x : Dimensionless\ninference base : demo.x as Dimensionless {\n  value 0\n  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n  conditioned on base_fit requires regime.base valid when 0 < 1\n}\n\n";

#[test]
fn validity_premises_follow_derived_from_and_the_model_observable() {
    let derived = TOY
            .replace(
                "role demo.x : Dimensionless\nmeasurement toy : demo.x as Dimensionless {\n",
                &format!("{PREMISED}measurement toy : demo.x as Dimensionless {{\n"),
            )
            .replace(
                "  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n}\n\ntheory",
                "  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n  derived from base\n}\n\ntheory",
            )
            .replace(
                "  theta : Dimensionless\n",
                "  theta : Dimensionless\n  assume regime.base\n",
            );
    let out = Case::new(&derived).run();
    assert_eq!(class(&out["toy_vs_model"]), "compared");
    for method in ["gaussian_ldlt", "bounded_gaussian", "consistency_graph"] {
        let out = Case::new(
            &derived
                .replace("valid when 0 < 1", "valid when 1 < 0")
                .replace("bounded_gaussian", method),
        )
        .run();
        assert_eq!(
            blocked(&out["toy_vs_model"]),
            (RefusalReason::DomainViolation, Some("base".to_string())),
            "{method}"
        );
    }
    let model_side = TOY
        .replace(
            "role demo.x : Dimensionless\nmeasurement toy : demo.x as Dimensionless {\n",
            &format!("{PREMISED}measurement toy : demo.x as Dimensionless {{\n"),
        )
        .replace(
            "toy ~ toy_model.demo.x\n  at     theta = 0\n",
            "toy ~ base\n",
        )
        .replace("bounded_gaussian", "gaussian_ldlt");
    let out = Case::new(&model_side).run();
    assert_eq!(class(&out["toy_vs_model"]), "compared");
    let out = Case::new(&model_side.replace("valid when 0 < 1", "valid when 1 < 0")).run();
    assert_eq!(
        blocked(&out["toy_vs_model"]),
        (RefusalReason::DomainViolation, Some("base".to_string()))
    );
}

fn sn_cov(c12: &str) -> serde_json::Value {
    let mut cov = data("sn.cov_stat.json");
    for i in 0..8 {
        for j in 0..8 {
            let entry = match (i, j) {
                (0, 1) | (1, 0) => c12,
                _ if i == j => "1",
                _ => "0",
            };
            cov["entries"][i][j] = entry.into();
        }
    }
    cov
}

#[test]
fn primitive_covariance_blocks_must_be_positive_definite_before_pooling() {
    let base = Case::new(SN)
        .edit("  select truncate observed x < 24.5 mag\n", "")
        .edit("gaussian(sigma = 0.01 mag)", "gaussian(sigma = 1 mag)");
    let spd = base
        .clone()
        .artifact("sn.cov_stat.json", &sn_cov("-0.99"))
        .run();
    assert_eq!(class(&spd["sn_vs_lcdm"]), "compared");
    for method in ["gaussian_ldlt", "consistency_graph"] {
        let case = base.clone().edit_all("gaussian_ldlt", method);
        let indefinite = case.artifact("sn.cov_stat.json", &sn_cov("-1.01")).run();
        assert_eq!(
            blocked(&indefinite["sn_vs_lcdm"]),
            (
                RefusalReason::NonPositiveDefiniteCovariance,
                Some("sn_mag".to_string())
            ),
            "{method}"
        );
    }
}

#[test]
fn shared_nuisance_sigma_must_be_positive() {
    let src = TOY
            .replace(
                "measurement toy",
                "nuisance zp : Dimensionless ~ gaussian(sigma = 1)\n  assuming stat.toy_gaussian\n\nmeasurement toy",
            )
            .replace(
                "  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n}\n\ntheory",
                "  shared zp along ones\n  noise gaussian(sigma = 1) assuming stat.toy_gaussian\n}\n\ntheory",
            );
    for method in ["gaussian_ldlt", "bounded_gaussian", "consistency_graph"] {
        let src = src.replace("bounded_gaussian", method);
        assert_eq!(class(&Case::new(&src).run()["toy_vs_model"]), "compared");
        for sigma in ["0", "-1"] {
            let out = Case::new(&src)
                .edit(
                    "zp : Dimensionless ~ gaussian(sigma = 1)",
                    &format!("zp : Dimensionless ~ gaussian(sigma = {sigma})"),
                )
                .run_lenient();
            assert_eq!(
                blocked(&out["toy_vs_model"]),
                (
                    RefusalReason::NonPositiveDefiniteCovariance,
                    Some("zp".to_string())
                ),
                "{method} sigma {sigma}"
            );
        }
    }
}

#[test]
fn covariate_masks_on_the_measured_outcome_are_not_ignorable() {
    let base = Case::new(SN).edit("  select truncate observed x < 24.5 mag\n", "");
    let covariate = base
            .clone()
            .edit(
                "  assuming calibration.host_dust_bound\n",
                "  assuming calibration.host_dust_bound\n  select mask covariate sn_table[\"z\"] < 0.9\n",
            )
            .run();
    let f = &covariate["sn_vs_lcdm"];
    assert_eq!(class(f), "compared", "{:?}", f.disposition);
    assert_eq!(measure(f, "n_selected"), q_int(7));
    for predicate in [
        "sn_table[\"m_B\"] == 22.104 mag",
        "sn_table[\"z\"] < 0.9 and sn_table[\"m_B\"] < 24 mag",
    ] {
        let outcome = base
            .clone()
            .edit(
                "  assuming calibration.host_dust_bound\n",
                &format!(
                    "  assuming calibration.host_dust_bound\n  select mask covariate {predicate}\n"
                ),
            )
            .run_lenient();
        assert_eq!(
            blocked(&outcome["sn_vs_lcdm"]),
            (
                RefusalReason::UnconsumedBias,
                Some("sn_mag.select".to_string())
            ),
            "{predicate}"
        );
    }
}

const DISTANCE: &str = "import std.statistics

assumption stat.g : StatisticalModel

role demo.d : Mpc
measurement dist : demo.d as Mpc {
  value 7.576 Mpc
  noise gaussian(sigma = 82 kpc) assuming stat.g
}

theory geo {
  D : Mpc
  predict demo.d = D
}

compare dist_check : dist ~ geo.demo.d
  at     D = 7576 kpc
  by gaussian_ldlt
";

#[test]
fn parsec_powers_cancel_exactly_and_meet_the_metre_by_enclosure() {
    let exact = Case::new(DISTANCE).run();
    assert_eq!(measure(&exact["dist_check"], "chi2"), q_zero());
    let pulled = Case::new(DISTANCE)
        .edit("D = 7576 kpc", "D = 7.494 Mpc")
        .run();
    assert_eq!(measure(&pulled["dist_check"], "chi2"), q_one());
    let metres = Case::new(DISTANCE)
        .edit("demo.d as Mpc", "demo.d as m")
        .edit("value 7.576 Mpc", "value 30856775814913673 m")
        .edit("sigma = 82 kpc", "sigma = 1 m")
        .edit("D = 7576 kpc", "D = 1 pc")
        .edit("D : Mpc", "D : m")
        .run();
    let f = &metres["dist_check"];
    assert!(!f.measures.contains_key("chi2"), "{:?}", f.measures);
    let (lo, hi) = (measure(f, "chi2.lo"), measure(f, "chi2.hi"));
    assert!(
        plumb::evaluate::num::q_rat(1, 25) < lo && hi < plumb::evaluate::num::q_rat(1, 20),
        "[{lo}, {hi}]"
    );
}

#[test]
fn non_positive_sigma_is_refused_before_squaring() {
    for sigma in ["0", "-1"] {
        for method in ["gaussian_ldlt", "bounded_gaussian"] {
            let out = Case::new(&TOY.replace("bounded_gaussian", method))
                .edit("sigma = 1)", &format!("sigma = {sigma})"))
                .run_lenient();
            assert_eq!(
                blocked(&out["toy_vs_model"]).0,
                RefusalReason::NonPositiveDefiniteCovariance,
                "{method} sigma {sigma}"
            );
        }
        let out = Case::new(STACK)
            .edit(
                "sigma = 0.3 mag) assuming",
                &format!("sigma = {sigma} mag) assuming"),
            )
            .run_lenient();
        assert_eq!(
            blocked(&out["stacked_check"]).0,
            RefusalReason::NonPositiveDefiniteCovariance,
            "stacked sigma {sigma}"
        );
    }
}

fn elaborated(src: String) -> ElaboratedProgram {
    std::thread::Builder::new()
        .stack_size(64 << 20)
        .spawn(move || {
            let file = SourceFile::with_id(FileId(0), "deep.plumb", src);
            let parsed = parse(&file);
            let (resolved, mut diags) = resolve_modules(&[parsed.module]);
            diags.extend(plumb::evaluate::graph::check_cycles(&resolved));
            let (elab, more) = elaborate(
                resolved,
                std::slice::from_ref(&file),
                &MemoryStore::default(),
            );
            diags.extend(more);
            assert!(
                diags.iter().all(|d| d.severity != Severity::Error),
                "{diags:?}"
            );
            elab
        })
        .unwrap()
        .join()
        .unwrap()
}

fn on_small_stack(elab: ElaboratedProgram) -> (Finding, BTreeSet<String>) {
    std::thread::Builder::new()
        .stack_size(256 << 10)
        .spawn(move || {
            let compare = &elab.resolved.compares["deep"];
            (
                evaluate_compare(&elab, compare),
                plumb::evaluate::graph::derived_upstreams(&elab, "deep"),
            )
        })
        .unwrap()
        .join()
        .unwrap()
}

const DEEP_HEAD: &str = "assumption stat.g : StatisticalModel\nassumption calib.root : CalibrationAndInstrument\n\nrole demo.x : Dimensionless\n\ntheory t {\n  theta : Dimensionless\n  predict anchor_bridge {\n    demo.x = theta\n  }\n}\n\ncompare anchor_check : o0 ~ t.anchor_bridge\n  at     theta = 1\n  accept chi2 <= 1\n  by gaussian_ldlt\n\n";

#[test]
fn deep_value_chains_evaluate_on_a_small_stack() {
    let n = 2000;
    let mut src = format!(
        "{DEEP_HEAD}measurement o0 : demo.x as Dimensionless {{\n  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  assuming calib.root\n}}\n"
    );
    for k in 1..=n {
        src.push_str(&format!(
            "measurement o{k} : demo.x as Dimensionless {{\n  value o{} + 0\n}}\n",
            k - 1
        ));
    }
    src.push_str(&format!(
            "theory trial extends t {{\n  predict demo.x = theta\n}}\n\ncompare deep : o{n} ~ trial.demo.x\n  at     theta = 1\n  accept chi2 <= 1\n  by gaussian_ldlt\n"
        ));
    let (f, upstreams) = on_small_stack(elaborated(src));
    assert_eq!(class(&f), "compared", "{f:?}");
    assert_eq!(exact_chi2(&f), q("0"));
    assert!(f.assumptions.contains("calib.root"));
    assert!(upstreams.is_empty());
}

#[test]
fn deep_def_chains_are_walked_on_a_small_stack() {
    let n = 20000;
    let mut src = format!(
        "{DEEP_HEAD}measurement o0 : demo.x as Dimensionless {{\n  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n}}\n\ndef d0 = 0 * o0\n"
    );
    for k in 1..=n {
        src.push_str(&format!("def d{k} = d{}\n", k - 1));
    }
    src.push_str(&format!(
            "theory trial extends t {{\n  predict demo.x = theta + d{n}\n}}\n\ncompare deep : o0 ~ trial.demo.x\n  at     theta = 1\n  accept chi2 <= 1\n  by gaussian_ldlt\n"
        ));
    let (f, _) = on_small_stack(elaborated(src));
    assert_eq!(blocked(&f).0, RefusalReason::CircularCalibration);
}

#[test]
fn deep_lineage_chains_gate_on_a_small_stack() {
    let n = 20000;
    let mut src = format!(
        "{DEEP_HEAD}assumption ontology.x : PhysicalOntology\n\ninference o0 : demo.x as Dimensionless {{\n  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  conditioned on fid requires ontology.x\n}}\n"
    );
    for k in 1..=n {
        src.push_str(&format!(
                "inference o{k} : demo.x as Dimensionless {{\n  value 1\n  noise gaussian(sigma = 1) assuming stat.g\n  derived from o{}\n}}\n",
                k - 1
            ));
    }
    src.push_str(&format!(
            "theory trial extends t {{\n  predict demo.x = theta\n}}\n\ncompare deep : o{n} ~ trial.demo.x\n  at     theta = 1\n  accept chi2 <= 1\n  by gaussian_ldlt\n"
        ));
    let (f, upstreams) = on_small_stack(elaborated(src));
    assert_eq!(
        blocked(&f),
        (
            RefusalReason::IncompatibleConditioning,
            Some("ontology.x".to_string())
        )
    );
    assert!(f.assumptions.contains("ontology.x"));
    assert!(upstreams.is_empty());
}

fn check_finding(src: &str, store: &MemoryStore) -> Finding {
    let report = plumb::check::check(&[SourceFile::new("test.plumb", src)], store);
    assert!(
        report
            .diagnostics
            .iter()
            .all(|d| d.severity != plumb::syntax::diag::Severity::Error),
        "{:?}",
        report.diagnostics
    );
    report.findings["agreement"].clone()
}

#[test]
fn invariant_claim_and_shared_systematic_ontology_lineage_block() {
    let base_inv = r#"
assumption ontology.unseen : PhysicalOntology
assumption stat.g : StatisticalModel

theory granting {
  theta : Dimensionless
  phi   : Dimensionless
  assume ontology.unseen
  predict demo.a = theta * phi
}

theory clean {
  y : Dimensionless
  predict demo.b = y
}

role demo.a : Dimensionless
measurement anchor : demo.a as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
}

claim scaling : forall s in (0, inf), invariant granting.demo.a under (theta, phi) -> (s * theta, phi / s)
  by exact_scaling

role demo.b : Dimensionless
inference downstream : demo.b as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  derived from scaling
}

compare agreement : downstream ~ clean.demo.b
  at     y = 1
  accept chi2 <= 1
  by gaussian_ldlt
"#;
    let f = check_finding(base_inv, &MemoryStore::default());
    assert_eq!(
        blocked(&f),
        (
            RefusalReason::IncompatibleConditioning,
            Some("ontology.unseen".to_string())
        ),
        "{f:?}"
    );

    let nuis_inf = r#"
assumption ontology.unseen : PhysicalOntology
assumption stat.g : StatisticalModel

nuisance zp_ont : Dimensionless ~ gaussian(sigma = 1)
  assuming ontology.unseen

theory clean {
  y : Dimensionless
  predict demo.b = y
}

role demo.b : Dimensionless
inference downstream : demo.b as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  derived from zp_ont
}

compare agreement : downstream ~ clean.demo.b
  at     y = 1
  accept chi2 <= 1
  by gaussian_ldlt
"#;
    let f = check_finding(nuis_inf, &MemoryStore::default());
    assert_eq!(
        blocked(&f),
        (
            RefusalReason::IncompatibleConditioning,
            Some("ontology.unseen".to_string())
        ),
        "{f:?}"
    );

    let nuis_meas = nuis_inf.replace("inference downstream", "measurement downstream");
    let report = plumb::check::check(
        &[SourceFile::new("nuis_meas.plumb", &nuis_meas)],
        &MemoryStore::default(),
    );
    assert!(
        report
            .diagnostics
            .iter()
            .any(|d| d.code == plumb::syntax::diag::Code::OntologyInMeasurement),
        "{:?}",
        report.diagnostics
    );
}

#[test]
fn aliased_stack_on_model_side_is_refused() {
    let src = r#"
assumption stat.g : StatisticalModel

role demo.o : Dimensionless
measurement origin : demo.o as Dimensionless {
  value 10
  noise gaussian(sigma = 1) assuming stat.g
}

role demo.x : Dimensionless
inference m1 : demo.x as Dimensionless {
  value 10
  noise gaussian(sigma = 1) assuming stat.g
  derived from origin
}

inference m2 : demo.x as Dimensionless {
  value 10
  noise gaussian(sigma = 1) assuming stat.g
  derived from origin
}

inference stacked_model : demo.x as Dimensionless {
  value m1 + m2
}

measurement obs : demo.x as Dimensionless {
  value 20
  noise gaussian(sigma = 1) assuming stat.g
}

compare agreement : obs ~ stacked_model
  accept chi2 <= 4
  by gaussian_ldlt
"#;
    let f = check_finding(src, &MemoryStore::default());
    assert_eq!(
        blocked(&f).0,
        RefusalReason::UnknownDatasetDependence,
        "{f:?}"
    );
}

#[test]
fn validity_lineage_follows_def_wrappers() {
    let src = r#"
assumption stat.g : StatisticalModel
assumption regime.r : RegimeApproximation

role demo.x : Dimensionless
inference base : demo.x as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on fid requires regime.r
    valid when 1 < 0
}

def wrapped_base = base

inference child : demo.x as Dimensionless {
  value 1
  noise gaussian(sigma = 1) assuming stat.g
  derived from wrapped_base
}

theory m {
  y : Dimensionless
  assume regime.r
  predict demo.x = y
}

compare agreement : child ~ m.demo.x
  at     y = 1
  accept chi2 <= 1
  by gaussian_ldlt
"#;
    let f = check_finding(src, &MemoryStore::default());
    assert_eq!(blocked(&f).0, RefusalReason::DomainViolation, "{f:?}");
}

#[test]
fn full_primitive_covariance_is_checked_before_row_masking() {
    use sha2::{Digest, Sha256};

    let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"a2","items":[{"id":"r1","role":"demo.v","unit":"1","coordinate":"z=0.5"},{"id":"r2","role":"demo.v","unit":"1","coordinate":"z=1.5"}]}"#;
    let axis_sha = format!("{:x}", Sha256::digest(axes));
    let tbl = format!(
        r#"{{"schema_version":"plumb.table/v1","id":"t2","axis_manifest_sha256":"{axis_sha}","columns":["z","v"],"rows":[{{"label":"r1","values":{{"z":"0.5","v":"1"}}}},{{"label":"r2","values":{{"z":"1.5","v":"1"}}}}]}}"#
    );
    let cov = format!(
        r#"{{"schema_version":"plumb.matrix/v1","id":"c2","axis_manifest_sha256":"{axis_sha}","labels":["r1","r2"],"includes":[],"entries":[["1","-1.01"],["-1.01","1"]]}}"#
    );
    let mut store = MemoryStore::default();
    store.insert_path("a.json", axis_sha, axes.to_vec());
    store.insert_path(
        "t.json",
        format!("{:x}", Sha256::digest(tbl.as_bytes())),
        tbl.into_bytes(),
    );
    store.insert_path(
        "c.json",
        format!("{:x}", Sha256::digest(cov.as_bytes())),
        cov.into_bytes(),
    );
    let src = r#"
assumption stat.g : StatisticalModel
artifact a : Axes from "a.json" rows 2
artifact t : Table from "t.json" axes a rows 2
artifact cov_mat : Matrix from "c.json" axes a

measurement obs : Vector[a, Dimensionless] {
  value  t["v"]
  noise  gaussian(cov = cov_mat) assuming stat.g
  select mask covariate t["z"] < 0.9
}

role demo.v : Dimensionless

theory m {
  y : Dimensionless
  predict demo.v(z) = y
}

compare agreement : obs ~ m.demo.v
  at     y = 1
  accept chi2 <= 4
  by gaussian_ldlt
"#;
    let f = check_finding(src, &store);
    assert_eq!(
        blocked(&f).0,
        RefusalReason::NonPositiveDefiniteCovariance,
        "{f:?}"
    );
}

#[test]
fn outcome_mask_via_def_or_aliased_artifact_is_refused() {
    use sha2::{Digest, Sha256};

    let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"a2","items":[{"id":"r1","role":"demo.v","unit":"1","coordinate":"z=0.5"},{"id":"r2","role":"demo.v","unit":"1","coordinate":"z=1.5"}]}"#;
    let axis_sha = format!("{:x}", Sha256::digest(axes));
    let tbl = format!(
        r#"{{"schema_version":"plumb.table/v1","id":"t2","axis_manifest_sha256":"{axis_sha}","columns":["z","v"],"rows":[{{"label":"r1","values":{{"z":"0.5","v":"1"}}}},{{"label":"r2","values":{{"z":"1.5","v":"9"}}}}]}}"#
    );
    let tbl_sha = format!("{:x}", Sha256::digest(tbl.as_bytes()));
    let mut store = MemoryStore::default();
    store.insert_path("a.json", axis_sha, axes.to_vec());
    store.insert_path("t.json", tbl_sha.clone(), tbl.as_bytes().to_vec());
    store.insert_path("t_copy.json", tbl_sha, tbl.into_bytes());

    let via_def = r#"
assumption stat.g : StatisticalModel
artifact a : Axes from "a.json" rows 2
artifact t : Table from "t.json" axes a rows 2
def hidden_v = t["v"]

measurement obs : Vector[a, Dimensionless] {
  value  t["v"]
  noise  gaussian(sigma = 1) assuming stat.g
  select mask covariate hidden_v == 1
}

role demo.v : Dimensionless

theory m {
  y : Dimensionless
  predict demo.v(z) = y
}

compare agreement : obs ~ m.demo.v
  at     y = 1
  accept chi2 <= 4
  by gaussian_ldlt
"#;
    let f = check_finding(via_def, &store);
    assert_eq!(blocked(&f).0, RefusalReason::UnconsumedBias, "{f:?}");

    let via_alias = via_def
        .replace(
            "def hidden_v = t[\"v\"]",
            "artifact t2 : Table from \"t_copy.json\" axes a rows 2",
        )
        .replace("hidden_v == 1", "t2[\"v\"] == 1");
    let f = check_finding(&via_alias, &store);
    assert_eq!(blocked(&f).0, RefusalReason::UnconsumedBias, "{f:?}");
}

#[test]
fn reversed_budget_profiles_unbounded_shifts_identically() {
    let src = r#"
assumption stat.g : StatisticalModel
bounded free_shift : abs(delta) <= inf

role demo.x : Dimensionless
measurement obs_a : demo.x as Dimensionless {
  value  0
  noise  gaussian(sigma = 1) assuming stat.g
  shared free_shift along 1
}

measurement obs_b : demo.x as Dimensionless {
  value  10
  noise  gaussian(sigma = 1) assuming stat.g
}

theory m {
  y : Dimensionless
  predict demo.x = y
}

compare agreement : obs_a, obs_b ~ m
  at     y = 0
  accept 1 >= chi2
  by bounded_gaussian
"#;
    let f = check_finding(src, &MemoryStore::default());
    assert_eq!(class(&f), "conflict", "{f:?}");
}

#[test]
fn cross_observable_included_nuisance_is_refused_in_joint_stacked_and_direct_compares() {
    use sha2::{Digest, Sha256};

    let axes = br#"{"schema_version":"plumb.axis_manifest/v1","id":"a1","items":[{"id":"r1","role":"demo.v","unit":"1","coordinate":"z=1"}]}"#;
    let axis_sha = format!("{:x}", Sha256::digest(axes));
    let tbl_a = format!(
        r#"{{"schema_version":"plumb.table/v1","id":"ta","axis_manifest_sha256":"{axis_sha}","columns":["v"],"rows":[{{"label":"r1","values":{{"v":"1"}}}}]}}"#
    );
    let tbl_b = format!(
        r#"{{"schema_version":"plumb.table/v1","id":"tb","axis_manifest_sha256":"{axis_sha}","columns":["v"],"rows":[{{"label":"r1","values":{{"v":"1"}}}}]}}"#
    );
    let cov_with_zp = format!(
        r#"{{"schema_version":"plumb.matrix/v1","id":"ca","axis_manifest_sha256":"{axis_sha}","labels":["r1"],"includes":["zp"],"entries":[["2"]]}}"#
    );
    let cov_stat = format!(
        r#"{{"schema_version":"plumb.matrix/v1","id":"cb","axis_manifest_sha256":"{axis_sha}","labels":["r1"],"includes":[],"entries":[["1"]]}}"#
    );

    let mut store = MemoryStore::default();
    store.insert_path("a.json", axis_sha, axes.to_vec());
    store.insert_path(
        "ta.json",
        format!("{:x}", Sha256::digest(tbl_a.as_bytes())),
        tbl_a.into_bytes(),
    );
    store.insert_path(
        "tb.json",
        format!("{:x}", Sha256::digest(tbl_b.as_bytes())),
        tbl_b.into_bytes(),
    );
    store.insert_path(
        "ca.json",
        format!("{:x}", Sha256::digest(cov_with_zp.as_bytes())),
        cov_with_zp.into_bytes(),
    );
    store.insert_path(
        "cb.json",
        format!("{:x}", Sha256::digest(cov_stat.as_bytes())),
        cov_stat.into_bytes(),
    );

    let header = r#"
assumption stat.g : StatisticalModel
assumption cal.zp : CalibrationAndInstrument

artifact a   : Axes   from "a.json"  rows 1
artifact ta  : Table  from "ta.json" axes a rows 1
artifact tb  : Table  from "tb.json" axes a rows 1
artifact ca  : Matrix from "ca.json" axes a includes zp
artifact cb  : Matrix from "cb.json" axes a

nuisance zp : Dimensionless ~ gaussian(sigma = 1) assuming cal.zp

measurement obs_inc : Vector[a, Dimensionless] {
  value ta["v"]
  noise gaussian(cov = ca) assuming stat.g
}

measurement obs_shared : Vector[a, Dimensionless] {
  value  tb["v"]
  noise  gaussian(cov = cb) assuming stat.g
  shared zp along 1
}

measurement obs_inc_b : Vector[a, Dimensionless] {
  value tb["v"]
  noise gaussian(cov = ca) assuming stat.g
}

measurement obs_shared_a : Vector[a, Dimensionless] {
  value  ta["v"]
  noise  gaussian(cov = cb) assuming stat.g
  shared zp along 1
}

role demo.v : Dimensionless

theory m {
  y : Dimensionless
  predict demo.v(z) = y
}
"#;

    // 1) Joint gaussian_ldlt: includes zp + shared zp -> refused.
    let joint_ldlt = format!(
        "{header}\ncompare agreement : obs_inc, obs_shared ~ m\n  at y = 1\n  accept chi2 <= 4\n  by gaussian_ldlt\n"
    );
    let f = check_finding(&joint_ldlt, &store);
    assert_eq!(
        blocked(&f).0,
        RefusalReason::UnknownDatasetDependence,
        "{f:?}"
    );

    // 2) Joint consistency_graph: includes zp + shared zp -> refused.
    let joint_cg = format!(
        "{header}\ncompare agreement : obs_inc, obs_shared ~ m\n  at y in [0, 2]\n  accept chi2 <= 4\n  by consistency_graph\n"
    );
    let f = check_finding(&joint_cg, &store);
    assert_eq!(
        blocked(&f).0,
        RefusalReason::UnknownDatasetDependence,
        "{f:?}"
    );

    // 3) Joint includes zp + includes zp -> refused.
    let joint_both_inc = format!(
        "{header}\ncompare agreement : obs_inc, obs_inc_b ~ m\n  at y = 1\n  accept chi2 <= 4\n  by gaussian_ldlt\n"
    );
    let f = check_finding(&joint_both_inc, &store);
    assert_eq!(
        blocked(&f).0,
        RefusalReason::UnknownDatasetDependence,
        "{f:?}"
    );

    // 4) Stacked affine difference: includes zp - shared zp -> refused.
    let stacked = format!(
        "{header}\ninference diff : Vector[a, Dimensionless] {{\n  value obs_inc - obs_shared\n}}\ncompare agreement : diff ~ m.demo.v\n  at y = 0\n  accept chi2 <= 4\n  by gaussian_ldlt\n"
    );
    let f = check_finding(&stacked, &store);
    assert_eq!(
        blocked(&f).0,
        RefusalReason::UnknownDatasetDependence,
        "{f:?}"
    );

    // 5) Direct observable-to-observable comparison: includes zp ~ shared zp -> refused.
    let direct = format!(
        "{header}\ncompare agreement : obs_inc ~ obs_shared\n  accept chi2 <= 4\n  by gaussian_ldlt\n"
    );
    let f = check_finding(&direct, &store);
    assert_eq!(
        blocked(&f).0,
        RefusalReason::UnknownDatasetDependence,
        "{f:?}"
    );

    // 6) Control pass: explicit shared zp on both observables pools cleanly.
    let explicit_shared = format!(
        "{header}\ncompare agreement : obs_shared_a, obs_shared ~ m\n  at y = 1\n  accept chi2 <= 4\n  by gaussian_ldlt\n"
    );
    let f = check_finding(&explicit_shared, &store);
    assert_eq!(class(&f), "compared", "{f:?}");

    // 7) The covariance bytes name their own module's `zp`, even behind an entry nuisance `zp`.
    let library = BTreeMap::from([(
        "lib".to_string(),
        SourceFile::with_id(
            plumb::syntax::span::FileId(1),
            "lib.plumb",
            header.replace("includes zp", ""),
        ),
    )]);
    let imported = |observed: &str| {
        let entry = format!(
            "import lib (obs_inc, obs_shared, obs_shared_a, m)\nnuisance zp : Dimensionless ~ gaussian(sigma = 1)\ncompare agreement : {observed} ~ m\n  at y = 1\n  accept chi2 <= 4\n  by gaussian_ldlt\n"
        );
        let report = plumb::check::check_with_modules(
            &[SourceFile::new("entry.plumb", entry)],
            &library,
            &store,
        );
        assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
        report.findings["agreement"].clone()
    };
    let f = imported("obs_inc, obs_shared");
    assert_eq!(
        blocked(&f).0,
        RefusalReason::UnknownDatasetDependence,
        "{f:?}"
    );
    let f = imported("obs_shared_a, obs_shared");
    assert_eq!(class(&f), "compared", "{f:?}");
}

#[test]
fn fiducial_of_does_not_hijack_observable_from_imported_module() {
    use plumb::check::check_with_modules;
    use plumb::syntax::span::{FileId, SourceFile};

    let mut libs = BTreeMap::new();
    libs.insert(
        "other".to_string(),
        SourceFile::with_id(
            FileId(1),
            "other.plumb",
            r#"
assumption regime.other : RegimeApproximation

-- Value 1000 would make abs(predicted / fiducial - 1) <= 0.1 fail if hijacked.
role demo.x : Dimensionless
prediction aaa_foreign_fiducial : demo.x as Dimensionless {
  value 1000
  derived from benchmark.foreign
  conditioned on shared_fit requires regime.other
}
"#,
        ),
    );
    let main = SourceFile::with_id(
        FileId(0),
        "main.plumb",
        r#"
import other

assumption regime.local : RegimeApproximation
assumption stat.g : StatisticalModel

inference obs : demo.x as Dimensionless {
  value 10
  noise gaussian(sigma = 1) assuming stat.g
  conditioned on shared_fit requires regime.local
    valid when abs(predicted / fiducial - 1) <= 0.1
}

theory m {
  y : Dimensionless
  assume regime.local
  predict demo.x = y
}

compare agreement : obs ~ m.demo.x
  at     y = 10
  accept chi2 <= 4
  by gaussian_ldlt
"#,
    );
    let report = check_with_modules(&[main], &libs, &MemoryStore::default());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(
        class(&report.findings["agreement"]),
        "compared",
        "{:?}",
        report.findings["agreement"]
    );
}

#[test]
fn joint_bounded_gaussian_allows_distinct_scalar_roles_under_theory() {
    let src = r#"
assumption stat.synthetic_gaussian: StatisticalModel
nuisance zp_phot: mag ~ gaussian(sigma = 0.015 mag) assuming stat.synthetic_gaussian
bounded ceph_metal_sys: abs(delta) <= 0.020 mag

role ceph.anchor_mag : mag
measurement anchor_ceph: ceph.anchor_mag as mag {
  value 12.583 mag
  noise gaussian(sigma = 0.01 mag) assuming stat.synthetic_gaussian
  shared zp_phot along 1
  shared ceph_metal_sys along 1
}

role ceph.host_mag : mag
measurement host_ceph: ceph.host_mag as mag {
  value 22.583 mag
  noise gaussian(sigma = 0.01 mag) assuming stat.synthetic_gaussian
  shared zp_phot along 1
  shared ceph_metal_sys along 1
}

theory ceph_model {
  mu_anchor: mag
  mu_host: mag
  M_W: mag
  predict anchor_bridge {
    ceph.anchor_mag = mu_anchor + M_W
  }
  predict ceph.host_mag = mu_host + M_W
}

compare agreement: anchor_ceph, host_ceph ~ ceph_model
  at mu_anchor = 18.477 mag, mu_host = 28.477 mag, M_W = -5.894 mag
  accept chi2 <= 2
  by bounded_gaussian
"#;
    let f = check_finding(src, &MemoryStore::default());
    assert_eq!(class(&f), "compared", "{f:?}");
}

#[test]
fn certified_power_handles_large_rationals_and_checks_the_base_domain() {
    let exponent = Real::Exact(q_from_str("4097/5000").unwrap());
    let eval = |base: Real| power(&V::new(base), &V::new(exponent.clone()));
    assert!(
        matches!(eval(Real::int(-2)), Err(EvalError::Domain(detail)) if detail.contains("nonnegative base"))
    );
    assert!(eval(Real::Approx(Interval::new(q_int(-1), q_int(1)))).is_err());
    assert!(eval(Real::int(2)).unwrap().into_real().unwrap().lo() > q_one());
    assert!(
        power(
            &BJet::lift(&Real::int(2)).unwrap(),
            &BJet::lift(&exponent).unwrap()
        )
        .is_ok()
    );
    assert!(
        power(
            &MPoly::lift(&Real::int(2)).unwrap(),
            &MPoly::lift(&exponent).unwrap()
        )
        .is_err()
    );
    assert_eq!(
        power(
            &V::new(Real::int(4)),
            &V::new(Real::Exact(q_from_str("1/2").unwrap()))
        )
        .unwrap()
        .into_real()
        .unwrap()
        .exact(),
        Some(&q_int(2))
    );
}

#[test]
fn opaque_benchmark_lineage_in_both_checkers() {
    for checker in ["gaussian_ldlt", "consistency_graph"] {
        let src = format!(
            "role test.rate: Dimensionless
inference left: test.rate = 0 +- 1 {{ derived from benchmark.common }}
inference right: test.rate = 0 +- 1 {{ derived from benchmark.common }}
theory fixed {{ predict test.rate = 0 }}
compare pair: left, right ~ fixed
  accept chi2 <= 9
  by {checker}
"
        );
        let finding = |src: &str| Case::new(src).run().remove("pair").unwrap();
        let shared = finding(&src);
        assert_eq!(blocked(&shared).0, RefusalReason::UnknownDatasetDependence);
        assert!(format!("{shared:?}").contains("benchmark.common"));
        let distinct = src.replacen("benchmark.common", "benchmark.a", 1);
        let pass = finding(&distinct);
        assert_eq!(class(&pass), "compared");
        let conflict = finding(&distinct.replace("right: test.rate = 0", "right: test.rate = 5"));
        assert_eq!(class(&conflict), "conflict");
        let circular = src
            .replace("inference right", "prediction right")
            .replace("left, right ~ fixed", "left ~ fixed")
            .replace("predict test.rate = 0", "predict test.rate = right");
        assert_eq!(
            blocked(&finding(&circular)).0,
            RefusalReason::CircularCalibration
        );
    }
}

#[test]
fn lfs_pointer_blocks_the_observation() {
    let case = Case::new(DESI).blob(
        "data/desi_bao.table.json",
        b"version https://git-lfs.github.com/spec/v1\n".to_vec(),
    );
    assert_eq!(
        blocked(&case.run_lenient()["desi_with_cdm"]).0,
        RefusalReason::MissingAsset
    );
}

#[test]
fn heavy_definition_exhausts_scalar_budget() {
    let mut src = String::from("role test.level: Dimensionless\ndef f0(x: Dimensionless) = x\n");
    for i in 1..=18 {
        let prev = i - 1;
        src.push_str(&format!(
            "def f{i}(x: Dimensionless) = f{prev}(2*x+1) + f{prev}(2*x)\n"
        ));
    }
    src.push_str("measurement y: test.level = 0 +- 1\ntheory flat {predict test.level = f18(0)}\ncompare agreement: y ~ flat accept chi2 <= 1 by gaussian_ldlt");
    let finding = Case::new(&src).run().remove("agreement").unwrap();
    assert!(
        matches!(&finding.execution,ExecutionState::Failed{error} if error.contains("evaluation step budget exhausted")),
        "{finding:?}"
    );
}

#[test]
fn large_diagram_budget() {
    let items: Vec<_> = (0..1701).map(|i| serde_json::json!({"id": format!("SN{i}"),"role":"sn.y","unit":"1","coordinate":format!("z={i}")})).collect();
    let axes =
        serde_json::json!({"id":"sn", "schema_version":"plumb.axis_manifest/v1","items":items});
    let repeated = std::iter::repeat_n("z", 63).collect::<Vec<_>>().join(" + ");
    let src = format!(
        "role sn.y: Dimensionless
artifact ax: Axes from \"sn.json\" rows 1701
measurement y: Vector[ax, Dimensionless] {{ value 0 noise gaussian(sigma = 1) }}
theory flat {{ predict sn.y(z) = 0 * ({repeated}) }}
compare diagram: y ~ flat
 accept chi2 <= 1
 by gaussian_ldlt"
    );
    let case = Case::new(&src).blob("sn.json", axes.to_string().into_bytes());
    assert_eq!(class(&case.run()["diagram"]), "compared");
    assert_eq!(
        class(&case.edit("= 0 *", "= 1 + 0 *").run()["diagram"]),
        "conflict"
    );
    let p = empty_program();
    let ctx = Ctx::new(&p).with_rows(usize::MAX);
    assert_eq!(ctx.step_limit, 500_000_000);
    ctx.steps.set(ctx.step_limit);
    let source = SourceFile::new("heavy.plumb", "1 + 1");
    let (expr, _) = plumb::syntax::parser::parse_expr(&source);
    assert_eq!(
        Ev::root(&ctx, None, &UnitScale::one())
            .real(&expr, &Env::new())
            .unwrap_err()
            .to_string(),
        "evaluation step budget exhausted"
    );
}

#[test]
fn joint_release_projections_classify_rows_objects_and_covariance() {
    let source = r#"
catalogue sky: "Objects with stable names"
release survey: "First release" objects sky
release newer: "Second release" objects sky
role flux: Dimensionless
artifact ax: Axes from "a" release survey
artifact bx: Axes from "b" release survey
artifact ta: Table from "x" axes ax
artifact tb: Table from "y" axes bx
measurement left: Vector[ax, Dimensionless] { value ta["v"] noise gaussian(sigma = 1) }
measurement right: Vector[bx, Dimensionless] { value tb["v"] noise gaussian(sigma = 1) }
theory fixed { predict flux = 0 }
compare pair: left, right ~ fixed accept chi2 <= 1 by gaussian_ldlt
"#;
    let axis = |id: &str, object: &str| serde_json::json!({"id":id,"coordinate":"z=1","role":"flux","unit":"1","object":object});
    let manifest = |items: Vec<serde_json::Value>| {
        serde_json::json!({"schema_version":"plumb.axis_manifest/v1","id":"data","items":items})
            .to_string()
            .into_bytes()
    };
    let fixture = |source: &str, id: &str, object: &str, value: &str, cross: &str| {
        let mut case = Case::new(source);
        for (ax, tab, row, obj, v) in [("a", "x", "1", "sn", "0"), ("b", "y", id, object, value)] {
            let bytes = manifest(vec![axis(row, obj)]);
            let table = serde_json::json!({"schema_version":"plumb.table/v1","id":tab,"axis_manifest_sha256":sha(&bytes),"columns":["v"],"rows":[{"label":row,"values":{"v":v}}]});
            case = case
                .blob(ax, bytes)
                .blob(tab, table.to_string().into_bytes());
        }
        let all = manifest(vec![axis("2", "other"), axis("1", "sn")]);
        let cov = serde_json::json!({"schema_version":"plumb.matrix/v1","id":"cov","axis_manifest_sha256":sha(&all),"labels":["2","1"],"includes":[],"entries":[["1",cross],[cross,"1"]]});
        case.blob("all", all)
            .blob("cov", cov.to_string().into_bytes())
            .run()
            .remove("pair")
            .unwrap()
    };
    assert_eq!(class(&fixture(source, "2", "other", "0", "0")), "compared");
    assert_eq!(class(&fixture(source, "2", "other", "5", "0")), "conflict");
    assert_eq!(
        fixture(source, "1", "sn", "0", "0").measures["overlap.class"],
        "Duplicate"
    );
    let newer = source.replace("from \"b\" release survey", "from \"b\" release newer");
    assert_eq!(
        fixture(&newer, "2", "sn", "0", "0").measures["overlap.class"],
        "SharedObjects"
    );
    let coupled = source.replace(
        "\"First release\" objects sky",
        "\"First release\" objects sky covariance cov",
    ) + "\nartifact allrows: Axes from \"all\" release survey\nartifact cov: Matrix from \"cov\" axes allrows\n";
    assert_eq!(
        class(&fixture(&coupled, "2", "other", "0", "0")),
        "compared"
    );
    assert_eq!(
        fixture(&coupled, "2", "other", "0", "0.1").measures["overlap.class"],
        "ReleaseCoupled"
    );
    let licensed = format!("{coupled}\ncorrelated pp_cal_hf: left, right cov cov\n");
    for method in ["gaussian_ldlt", "bounded_gaussian", "consistency_graph"] {
        let source = licensed.replace("by gaussian_ldlt", &format!("by {method}"));
        assert_eq!(
            class(&fixture(&source, "2", "other", "0", "0.5")),
            "compared"
        );
        assert_eq!(
            class(&fixture(&source, "2", "other", "1", "0.5")),
            "conflict"
        );
        assert_eq!(
            blocked(&fixture(&source, "2", "other", "0", "2")).0,
            RefusalReason::NonPositiveDefiniteCovariance
        );
        assert_eq!(
            fixture(&source, "1", "sn", "0", "0.5").measures["overlap.class"],
            "Duplicate"
        );
        let inconsistent = source.replace("sigma = 1", "sigma = 2");
        assert_eq!(
            blocked(&fixture(&inconsistent, "2", "other", "0", "0.5")).0,
            RefusalReason::UnknownDatasetDependence
        );
    }
    let missing = source.to_owned()
        + "\nartifact allrows: Axes from \"all\" release newer\nartifact cov: Matrix from \"cov\" axes allrows\ncorrelated incomplete: left, right cov cov\n";
    assert_eq!(
        blocked(&fixture(&missing, "2", "other", "0", "0.1")).0,
        RefusalReason::AxisMismatch
    );
    let whole = source.replace("left, right ~", "summary, right ~")
        + "\ninference summary: flux = 0 +- 1 { derived from survey }\n";
    assert_eq!(
        fixture(&whole, "2", "other", "0", "0").measures["overlap.class"],
        "Duplicate"
    );
    let derived_table = source.replace("left, right ~", "summary, right ~")
        + "\ninference summary: flux = 0 +- 1 { derived from ta }\n";
    assert_eq!(
        fixture(&derived_table, "1", "sn", "0", "0").measures["overlap.class"],
        "Duplicate"
    );
    let derived_axes = source.replace("left, right ~", "summary, right ~")
        + "\ninference summary: flux = 0 +- 1 { derived from ax }\n";
    assert_eq!(
        fixture(&derived_axes, "1", "sn", "0", "0").measures["overlap.class"],
        "Duplicate"
    );
}

fn fits_image(shape: &[usize], data: &[f64]) -> Vec<u8> {
    let mut cards = vec![
        "SIMPLE  = T".to_string(),
        "BITPIX  = -64".into(),
        format!("NAXIS   = {}", shape.len()),
    ];
    for (i, n) in shape.iter().rev().enumerate() {
        cards.push(format!("NAXIS{:<3}= {n}", i + 1));
    }
    cards.push("END".into());
    let mut bytes: Vec<_> = cards
        .iter()
        .flat_map(|c| format!("{c:<80}").into_bytes())
        .collect();
    bytes.resize(2880, b' ');
    bytes.extend(data.iter().flat_map(|v| v.to_be_bytes()));
    bytes.resize(bytes.len().div_ceil(2880) * 2880, 0);
    bytes
}

#[test]
fn fits_vector_and_covariance() {
    let src = r#"role test.flux: Dimensionless
artifact ax: Axes from "a"
artifact data: FITS from "v" axes ax
artifact cov: FITS from "c" axes ax, ax
measurement y: Vector[ax, Dimensionless] {value data noise gaussian(cov = cov)}
theory flat {predict test.flux = 0}
compare agreement: y ~ flat accept chi2 <= 14 by gaussian_ldlt"#;
    let axes = serde_json::json!({"schema_version":"plumb.axis_manifest/v1","id":"a","items":(1..=3).map(|i|serde_json::json!({"id":i.to_string(),"role":"test.flux","unit":"1","coordinate":""})).collect::<Vec<_>>()});
    let asha = sha(axes.to_string().as_bytes());
    let table = serde_json::json!({"schema_version":"plumb.table/v1","id":"v","axis_manifest_sha256":asha,"columns":["v"],"rows":(1..=3).map(|i|serde_json::json!({"label":i.to_string(),"values":{"v":i.to_string()}})).collect::<Vec<_>>()});
    let matrix = serde_json::json!({"schema_version":"plumb.matrix/v1","id":"c","axis_manifest_sha256":asha,"labels":["1","2","3"],"includes":[],"entries":[["1","0","0"],["0","1","0"],["0","0","1"]]});
    let twin = Case::new(
        &src.replace("data: FITS", "data: Table")
            .replace("cov: FITS", "cov: Matrix")
            .replace("axes ax, ax", "axes ax")
            .replace("value data ", "value data[\"v\"] "),
    )
    .blob("a", axes.to_string().into_bytes())
    .blob("v", table.to_string().into_bytes())
    .blob("c", matrix.to_string().into_bytes())
    .run();
    let case = Case::new(src)
        .blob("a", axes.to_string().into_bytes())
        .blob("v", fits_image(&[3], &[1., 2., 3.]))
        .blob(
            "c",
            fits_image(&[3, 3], &[1., 0., 0., 0., 1., 0., 0., 0., 1.]),
        );
    let pass = &case.run()["agreement"];
    assert_eq!(measure(pass, "chi2"), q("14"));
    assert_eq!(measure(pass, "chi2"), measure(&twin["agreement"], "chi2"));
    assert_eq!(class(pass), "compared");
    assert_eq!(
        class(&case.clone().edit("<= 14", "<= 13").run()["agreement"]),
        "conflict"
    );
    assert_eq!(
        blocked(
            &case
                .blob(
                    "c",
                    fits_image(&[3, 3], &[1., 0., 0., 1., 1., 0., 0., 0., 1.])
                )
                .run()["agreement"]
        )
        .0,
        RefusalReason::NonPositiveDefiniteCovariance
    );
}

#[test]
fn csv_photometry_matches_json() {
    let src = format!(
        "{SN_LEAVES}
measurement curve: Vector[sn_axes, mag] {{ value sn_table[\"m_B\"] noise gaussian(sigma = 1 mag) }}
theory flat {{ predict photometry.peak_mag_b = 23 mag }}
compare agreement: curve ~ flat accept chi2 <= 20 by gaussian_ldlt"
    );
    let want = Case::new(&src).run().remove("agreement").unwrap();
    let json = data("sn.table.json");
    let mut csv = String::from("id,m_B\n");
    for row in json["rows"].as_array().unwrap() {
        csv.push_str(&format!(
            "{},{}\n",
            row["label"].as_str().unwrap(),
            row["values"]["m_B"].as_str().unwrap()
        ));
    }
    let case = Case::new(&src.replace(": Table from", ": CSV layout table labels \"id\" from"))
        .blob("data/sn.table.json", csv.into_bytes());
    let got = &case.run()["agreement"];
    assert_eq!(class(got), "compared");
    assert_eq!(measure(got, "chi2"), measure(&want, "chi2"));
    assert_eq!(
        class(&case.clone().edit("23 mag", "100 mag").run()["agreement"]),
        "conflict"
    );
    assert_eq!(
        blocked(
            &case
                .edit("labels \"id\"", "labels \"m_B\" objects \"id\"")
                .run_lenient()["agreement"]
        )
        .0,
        RefusalReason::MissingAsset
    );
}

fn dense_comparison(n: usize, csv: bool) -> Case {
    let source = r#"
role test.y: Dimensionless
artifact ax: Axes from "a"
artifact cov: FITS from "c" axes ax, ax
nuisance zp: Dimensionless ~ gaussian(sigma = 0.1)
measurement y: Vector[ax, Dimensionless] {
 value 0
 shared zp along ones
 bounded offset: abs(delta) <= 0.01 along ones
 noise gaussian(cov = cov)
}
theory model { predict test.y = 0 }
compare agreement: y ~ model accept chi2 <= 1 by gaussian_ldlt
"#;
    let axes = serde_json::json!({"schema_version":"plumb.axis_manifest/v1","id":"a","items":(0..n).map(|i|serde_json::json!({"id":i.to_string(),"role":"test.y","coordinate":"","unit":"1"})).collect::<Vec<_>>()});
    let diag: Vec<_> = (0..n * n)
        .map(|i| if i / n == i % n { 1. } else { 0. })
        .collect();
    let source = if csv {
        source
            .replace("FITS", "CSV layout count_prefixed delimiter \" \"")
            .replace(
                "nuisance zp:",
                "artifact tabledata: CSV from \"table\" axes ax labels \"id\"\nnuisance zp:",
            )
            .replace("value 0", "value tabledata[\"flux\"]")
    } else {
        source.to_string()
    };
    let bytes = if csv {
        let mut text = format!("{n}\n");
        for v in diag {
            text.push(if v == 1. { '1' } else { '0' });
            text.push('\n');
        }
        text.into_bytes()
    } else {
        fits_image(&[n, n], &diag)
    };
    let case = Case::new(&source)
        .blob("a", axes.to_string().into_bytes())
        .blob("c", bytes);
    if csv {
        let mut table = String::from("id,flux\n");
        for i in 0..n {
            table.push_str(&format!("{i},0\n"));
        }
        case.blob("table", table.into_bytes())
    } else {
        case
    }
}

#[test]
fn large_covariance_verdicts() {
    for case in [dense_comparison(200, false), dense_comparison(1701, true)] {
        let pass = &case.run()["agreement"];
        assert_eq!(class(pass), "compared", "{pass:?}");
        assert!(measure(pass, "chi2.hi") <= q_one());
        let conflict = case.clone().edit("test.y = 0", "test.y = 5").run();
        assert_eq!(
            conflict_kind(&conflict["agreement"]),
            ConflictKind::CertifiedEnclosure
        );
        assert!(measure(&conflict["agreement"], "chi2.lo") > q_one());
    }
    let small = dense_comparison(2, true);
    let indef = small.clone().blob("c", b"2\n1 2 2 1".to_vec()).run();
    assert_eq!(
        blocked(&indef["agreement"]).0,
        RefusalReason::NonPositiveDefiniteCovariance
    );
    let collision = small
        .clone()
        .blob("c", b"2\n1 0.10 0.100000000000000001 1".to_vec())
        .run();
    assert_eq!(
        blocked(&collision["agreement"]).0,
        RefusalReason::NonPositiveDefiniteCovariance
    );
    let equivalent = small.clone().blob("c", b"2\n1 0.10 1e-1 1".to_vec()).run();
    assert_eq!(class(&equivalent["agreement"]), "compared");
    let ill = small.blob("c", b"2\n1 1 1 1".to_vec()).run();
    assert_eq!(class(&ill["agreement"]), "unresolved");
    let network = dense_comparison(200, false).edit("by gaussian_ldlt", "by consistency_graph");
    assert_eq!(class(&network.run()["agreement"]), "compared");
    assert_eq!(
        conflict_kind(&network.edit("test.y = 0", "test.y = 5").run()["agreement"]),
        ConflictKind::CertifiedEnclosure
    );
}

#[test]
fn validated_graph_conflict_reports_bounds_from_excluded_subboxes() {
    let case = dense_comparison(2, true)
        .edit(
            "theory model { predict test.y = 0 }",
            "theory model { t: Dimensionless\n predict test.y = 1 - t * (1 - t) }",
        )
        .edit(
            "accept chi2 <= 1 by gaussian_ldlt",
            "at t in [0, 1]\n accept chi2 <= 0.1 by consistency_graph",
        );
    let f = &case.run()["agreement"];
    assert_eq!(conflict_kind(f), ConflictKind::CertifiedEnclosure);
    assert!(measure(f, "chi2.lo") > q("0.1"), "{f:?}");
}

#[test]
fn outcome_mask_on_upstream_literal_observable_is_refused() {
    let src = r#"
role test.y: Dimensionless
measurement raw: test.y = 7 +- 1
measurement toy: test.y {
  value raw
  select mask covariate raw < 10
}
theory flat { predict test.y = 0 }
compare agreement: toy ~ flat accept chi2 <= 100 by gaussian_ldlt
"#;
    let f = &Case::new(src).run()["agreement"];
    assert_eq!(blocked(f).0, RefusalReason::UnconsumedBias);
}

#[test]
fn csv_table_on_release_bound_axes_requires_labels_or_objects() {
    let src = r#"
role test.y: Dimensionless
release survey: "Test release"
artifact ax: Axes from "a" release survey
artifact tab: CSV from "t" axes ax
measurement y: Vector[ax, Dimensionless] {
  value tab["v"]
  noise gaussian(sigma = 1)
}
theory flat { predict test.y = 0 }
compare agreement: y ~ flat accept chi2 <= 10 by gaussian_ldlt
"#;
    let axes = serde_json::json!({
        "schema_version": "plumb.axis_manifest/v1",
        "id": "a",
        "items": [{"id": "r1", "role": "test.y", "unit": "1", "coordinate": ""}]
    });
    let mut store = MemoryStore::default();
    let axes_bytes = axes.to_string().into_bytes();
    store.insert_path("a", sha(&axes_bytes), axes_bytes);
    let csv_bytes = b"v\n1\n".to_vec();
    store.insert_path("t", sha(&csv_bytes), csv_bytes);
    let file = SourceFile::new("entry.plumb", src);
    let parsed = parse(&file);
    let (resolved, _) = resolve_modules(&[parsed.module]);
    let (_, diags) = elaborate(resolved, &[file], &store);
    assert!(
        diags
            .iter()
            .any(|d| d.code == plumb::syntax::diag::Code::ArtifactShapeMismatch),
        "{diags:?}"
    );
}

#[test]
fn validated_graph_requires_the_whole_rule_domain_before_accepting_a_witness() {
    let case = dense_comparison(2, true)
        .edit(
            "theory model { predict test.y = 0 }",
            "role test.input\ntheory model { t: Dimensionless\n predict test.input = t }\nrule guarded: (test.input) -> test.y valid when input >= 0 = 0",
        )
        .edit(
            "accept chi2 <= 1 by gaussian_ldlt",
            "at t in [0, 1] witness t = 0.5 accept chi2 <= 1 by consistency_graph",
        );
    assert_eq!(class(&case.run()["agreement"]), "compared");
    let outside = case.edit("t in [0, 1]", "t in [-1, 1]").run();
    assert_eq!(
        blocked(&outside["agreement"]).0,
        RefusalReason::DomainViolation
    );
}

#[test]
fn validated_graph_requires_rule_and_observation_guards_over_the_same_box() {
    let case = dense_comparison(2, true)
        .edit("measurement y:", "assumption stat.local: StatisticalModel\ninference y:")
        .edit(" noise gaussian", " conditioned on local_template requires stat.local valid when predicted <= 1\n noise gaussian")
        .edit("theory model { predict test.y = 0 }", "role test.input\ntheory model { t: Dimensionless\n assume stat.local\n predict test.input = t }\nrule guarded: (test.input) -> test.y valid when input >= 0 = input")
        .edit("accept chi2 <= 1 by gaussian_ldlt", "at t in [0, 1] witness t = 0 accept chi2 <= 1 by consistency_graph");
    assert_eq!(class(&case.run()["agreement"]), "compared");
    let singular = case
        .clone()
        .edit("predicted <= 1", "1 / (predicted - 1) < 0")
        .run();
    assert_eq!(
        blocked(&singular["agreement"]),
        (RefusalReason::DomainViolation, Some("y".into()))
    );
    for (domain, owner) in [("[0, 2]", "y"), ("[-1, 1]", "guarded")] {
        let results = case.clone().edit("[0, 1]", domain).run();
        let finding = &results["agreement"];
        assert_eq!(
            blocked(finding),
            (RefusalReason::DomainViolation, Some(owner.into()))
        );
        assert!(!finding.measures.contains_key("chi2.hi"));
        assert!(!finding.measures.contains_key("witness.t"));
    }
}

#[test]
fn projected_pair_minimality_keeps_the_joint_cut_on_each_deletion() {
    let case = dense_comparison(65, false)
        .edit("noise gaussian(cov = cov)", "noise gaussian(sigma = 1)")
        .edit("theory model { predict test.y = 0 }", r#"
role near_role
role far_role
measurement near: near_role = -1 +- 1
measurement far: far_role = 10 +- 1
theory model {
  t in [0, 10]
  predict near_role = (t - t) + t
  predict far_role = t
  predict test.y = 0
}"#)
        .edit("y ~ model accept chi2 <= 1 by gaussian_ldlt", "y, near, far ~ model accept near.chi2 <= 4, far.chi2 <= 1, chi2 <= 0.25 by consistency_graph");
    // The named cuts alone require t <= 1 and t >= 9. Under the joint cut,
    // near already conflicts by itself: its minimum squared residual is 1.
    let near = case
        .clone()
        .edit("y, near, far ~ model", "near ~ model")
        .edit(", far.chi2 <= 1", "")
        .run();
    assert_eq!(class(&near["agreement"]), "conflict");
    let far = case
        .clone()
        .edit("y, near, far ~ model", "far ~ model")
        .edit("near.chi2 <= 4, ", "")
        .run();
    assert_eq!(class(&far["agreement"]), "compared");
    let findings = case.run();
    let joint = &findings["agreement"];
    assert_eq!(class(joint), "conflict", "{joint:?}");
    assert_eq!(joint.measures["conflict_core"], "near");
    assert_eq!(joint.measures["conflict_core.minimal"], "proved");
}

#[test]
fn disjoint_projections_defer_to_exact_pair_search_for_a_joint_cut() {
    let case = dense_comparison(65, false)
        .edit("noise gaussian(cov = cov)", "noise gaussian(sigma = 1)")
        .edit("theory model { predict test.y = 0 }", r#"
role near_role
role far_role
measurement near: near_role = 0 +- 1
measurement far: far_role = 6 +- 1
theory model {
  t in [-2, 8]
  predict near_role = t
  predict far_role = t
  predict test.y = 0
}"#)
        .edit("y ~ model accept chi2 <= 1 by gaussian_ldlt", "y, near, far ~ model accept near.chi2 <= 1, far.chi2 <= 1, chi2 <= 100 by consistency_graph");
    let findings = case.run();
    let finding = &findings["agreement"];
    // The large run requires the validated path. A global cut disables the
    // marginal checker, so the disjoint projection must defer to the exact pair.
    assert!(
        matches!(
            &finding.disposition,
            Disposition::Evaluated { outcome: Outcome::Conflict { witness, .. } }
                if witness.starts_with("no shared assignment satisfies the declared budgets for core")
        ),
        "{finding:?}"
    );
    assert_eq!(finding.measures["conflict_core"], "far,near");
    assert_eq!(finding.measures["conflict_core.minimal"], "proved");
    assert_eq!(finding.measures["conflict_cores.complete"], "false");
}

#[test]
fn correlated_pair_changes_large_joint_verdict() {
    let mut source = String::from("role flux: Dimensionless\ntheory zero { predict flux = 0 }\n");
    let names: Vec<_> = (0..65).map(|i| format!("y{i}")).collect();
    for (i, name) in names.iter().enumerate() {
        let value = match i {
            0 => 1,
            1 => -1,
            _ => 0,
        };
        source.push_str(&format!("measurement {name}: flux = {value} +- 1\n"));
    }
    source.push_str(&format!(
        "compare joint_test: {} ~ zero accept chi2 <= 3 by gaussian_ldlt\n",
        names.join(", ")
    ));
    assert_eq!(class(&Case::new(&source).run()["joint_test"]), "compared");
    source.push_str("correlated first_pair: y1, y0 cov 0.5\n");
    let finding = Case::new(&source).run().remove("joint_test").unwrap();
    assert_eq!(class(&finding), "conflict", "{finding:?}");
}

#[test]
fn rectangular_cross_covariance_refuses_rescaled_and_mismatched_unit_runs() {
    let run_case = |a_unit: &str, a_axis_unit: &str, extra_stage: &str| {
        let src = format!(
            r#"role test.v: m/s
artifact ax: Axes from "ax"
artifact bx: Axes from "bx"
artifact ta: Table from "ta" axes ax
artifact tb: Table from "tb" axes bx
artifact cross: FITS from "cross" axes ax, bx
measurement a: Vector[ax, {a_unit}] {{
  value ta["v"]
  noise gaussian(sigma = 1 {a_unit})
  {extra_stage}
}}
measurement b: Vector[bx, m/s] {{
  value tb["v"]
  noise gaussian(sigma = 1 m/s)
}}
correlated ab: a, b cov cross
theory zero {{ predict test.v = 0 m/s }}
compare joint_test: a, b ~ zero accept chi2 <= 4 by gaussian_ldlt
"#
        );
        let ax = serde_json::json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "ax",
            "items": [{"id": "a1", "role": "test.v", "unit": a_axis_unit, "coordinate": ""}]
        });
        let bx = serde_json::json!({
            "schema_version": "plumb.axis_manifest/v1",
            "id": "bx",
            "items": [{"id": "b1", "role": "test.v", "unit": "m/s", "coordinate": ""}]
        });
        let ax_b = ax.to_string().into_bytes();
        let bx_b = bx.to_string().into_bytes();
        let ta = serde_json::json!({
            "schema_version": "plumb.table/v1",
            "id": "ta",
            "axis_manifest_sha256": sha(&ax_b),
            "columns": ["v"],
            "rows": [{"label": "a1", "values": {"v": "0"}}]
        })
        .to_string()
        .into_bytes();
        let tb = serde_json::json!({
            "schema_version": "plumb.table/v1",
            "id": "tb",
            "axis_manifest_sha256": sha(&bx_b),
            "columns": ["v"],
            "rows": [{"label": "b1", "values": {"v": "0"}}]
        })
        .to_string()
        .into_bytes();
        let cross_b = fits_image(&[1, 1], &[0.5]);
        let mut store = MemoryStore::default();
        for (p, b) in [
            ("ax", ax_b),
            ("bx", bx_b),
            ("ta", ta),
            ("tb", tb),
            ("cross", cross_b),
        ] {
            store.insert_path(p, sha(&b), b);
        }
        let report = plumb::check::check(&[SourceFile::new("entry.plumb", &src)], &store);
        assert!(
            !report
                .diagnostics
                .iter()
                .any(|d| d.severity == Severity::Error),
            "{:#?}",
            report.diagnostics
        );
        report.findings["joint_test"].clone()
    };

    // Matching units and unrescaled (or pure translation): passes cleanly.
    assert_eq!(class(&run_case("m/s", "m/s", "")), "compared");
    assert_eq!(
        class(&run_case("m/s", "m/s", "transform x => x + 0 m/s")),
        "compared"
    );

    // Rescaled observable (slope != 1): refused.
    assert_eq!(
        blocked(&run_case("m/s", "m/s", "transform x => 2 * x")).0,
        RefusalReason::AxisMismatch
    );

    // Observable row units (km/s) disagree with cross-covariance axis unit (m/s): refused.
    assert_eq!(
        blocked(&run_case("km/s", "m/s", "")).0,
        RefusalReason::AxisMismatch
    );
}

#[test]
fn gaussian_bound_measures_distance_to_the_threshold_in_observation_units() {
    let fs = Case::new(
        r#"
role distance: m
measurement reading: distance {value 2000 m noise gaussian(sigma = 100 m)}
condition scaled(x: m, b: m) = 2 * x - b <= b
condition reversed(x: m, b: m) = -2 * b <= -2 * x
condition nonlinear(x: m, b: m) = x^2 <= b^2
compare at_budget: reading ~ scaled(1 km) accept excess <= 10 by gaussian_bound
compare outside: reading ~ reversed(1 km) accept excess < 10 by gaussian_bound
compare unsupported: reading ~ nonlinear(1 km) accept excess <= 10 by gaussian_bound
"#,
    )
    .run();
    for (id, outcome) in [("at_budget", "compared"), ("outside", "conflict")] {
        assert_eq!(class(&fs[id]), outcome);
        assert_eq!(measure(&fs[id], "bound"), q("1000"));
        assert_eq!(measure(&fs[id], "excess"), q("10"));
    }
    assert_eq!(
        blocked(&fs["unsupported"]).0,
        RefusalReason::IncompatibleConditioning
    );
}
