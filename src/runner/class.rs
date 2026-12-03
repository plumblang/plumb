// TODO(python-escapes): add native CAMB adapter, full-box CMB likelihood coverage, and
// modified-early DESI template validation to retire plumb-hubble/scripts/{spectral_point,literature_reference}.py.
use super::{ClassPin, RunnerError, lean, memo::DiskMemo};
use crate::check::audit::AuditMode;
use crate::check::{ParsedProgram, Report, audit::Audit};
use crate::domain::verdict::{BackendPoint, BackendQuantity, BackendTier, BackendTrust};
use crate::evaluate::linalg::CertificateSession;
use crate::evaluate::num::{Q, q_canonical, q_from_decimal, q_from_str, q_int};
use crate::evidence::sha256_hex;
use crate::loader::LoadedProgram;
use crate::syntax::ast::{Decimal, Expr, ExprKind, Member, Param};
use crate::syntax::parser::{parse_expr, type_text};
use crate::syntax::span::{SourceFile, Spanned};
use num_traits::Zero;
use std::{
    collections::BTreeMap,
    fs,
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

fn invalid(detail: impl Into<String>) -> RunnerError {
    RunnerError::Validation(detail.into())
}

const TABLES: &[(&str, &str)] = &[
    (
        "external/HyRec2020/Alpha_inf.dat",
        "357101049c9382e90e5e1e896961407d3b465b61b78de9750b852c05ea4d1023",
    ),
    (
        "external/HyRec2020/R_inf.dat",
        "ce914f4b552ba55ba00f7916f36b0986f19adfdb638e5aefae91f7b2d05a8112",
    ),
    (
        "external/HyRec2020/fit_swift.dat",
        "46a644d7d2633b8f13080f9062df9b72a2e5adfa956d70d32ad1d7f4ec0a4641",
    ),
    (
        "external/HyRec2020/two_photon_tables.dat",
        "93d23871e21c40f5b72a6ef9acf3eb7be054735c8aee9401e455736c1d9d8cf9",
    ),
    (
        "external/HyRec2020/two_photon_tables_hires.dat",
        "db201c729a38c7919172cf080c8ba44cdf8e6b131a6eaa8adcbc9e58fd4d0c93",
    ),
    (
        "external/heating/Galli_et_al_2013.dat",
        "8bc1a12eb0d81df187839a14d5b1e92d32c3175e3066e47683cd3ce1fe218577",
    ),
];

#[derive(Clone, Copy, PartialEq)]
enum Solver {
    Class,
    Ede,
}
impl Solver {
    fn name(self) -> &'static str {
        match self {
            Self::Class => "class",
            Self::Ede => "class_ede",
        }
    }
    fn version(self) -> &'static str {
        match self {
            Self::Class => "v3.4.4",
            Self::Ede => "v3.2.2",
        }
    }
    fn source_revision(self) -> &'static str {
        match self {
            Self::Class => "3ad9caf3f9425cc7d6e17298e82c5b7b61f7bee3",
            Self::Ede => "5a131c91d657dd9a7c6364cc45b038710f8d0d97",
        }
    }
    fn bbn(self) -> (&'static str, &'static str) {
        match self {
            Self::Class => (
                "external/bbn/sBBN_2025.dat",
                "321b3adc1ffd711d67be1f5a56948191a1121bf1e4864aa0212c4aa556ee670e",
            ),
            Self::Ede => (
                "external/bbn/sBBN_2017.dat",
                "b72607a3a2f9134130cb2c09c0140d4f68c5916962e83fc6740a664bd5b69ea5",
            ),
        }
    }
    fn config(self, inputs: &[String]) -> Result<String, RunnerError> {
        let common = "N_ncdm = 1\nm_ncdm = 0.06\nT_cmb = 2.7255\nYHe = BBN\nrecombination = HyRec\nbackground_verbose = 1\nthermodynamics_verbose = 1\nwrite_warnings = yes\nroot = point_\n";
        let (cosmology, mechanism) = match (self, inputs) {
            (Self::Class, [h, b, c, n, m]) => (
                (h, b, c),
                format!(
                    "base_path = .\nN_ur = {n}\nvarying_fundamental_constants = instantaneous\nvarying_transition_redshift = 50\nvarying_me = {m}\n"
                ),
            ),
            (Self::Ede, [h, b, c, f, z, t]) => (
                (h, b, c),
                format!(
                    "sBBN file = external/bbn/sBBN_2017.dat\nhyrec_path = external/HyRec2020/\nGalli_file = external/heating/Galli_et_al_2013.dat\nN_ur = 2.0328\nOmega_Lambda = 0\nOmega_fld = 0\nOmega_scf = -1\nattractor_ic_scf = no\nscf_parameters = 1, 1, 1, 1, 1, 0\nscf_tuning_index = 3\nn_scf = 3\nCC_scf = 1\nfEDE = {f}\nlog10z_c = {z}\nthetai_scf = {t}\n"
                ),
            ),
            _ => {
                return Err(invalid(format!(
                    "wrong number of point coordinates for {}",
                    self.name()
                )));
            }
        };
        let (h, b, c) = cosmology;
        Ok(format!(
            "h = {h}\nomega_b = {b}\nomega_cdm = {c}\n{common}{mechanism}"
        ))
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Quantity {
    Drag,
    ThetaStar,
    ThetaVisibility,
}
impl Quantity {
    fn unit(self) -> &'static str {
        if self == Self::Drag {
            "Mpc"
        } else {
            "Dimensionless"
        }
    }
    fn line(self) -> &'static str {
        match self {
            Self::Drag => "with comoving sound horizon rs = ",
            Self::ThetaStar => "giving an angle 100*theta_* = ",
            Self::ThetaVisibility => "sound horizon angle 100*theta_s = ",
        }
    }
    fn parse(self, stdout: &str) -> Result<(Q, Q), RunnerError> {
        let mut matches = stdout
            .lines()
            .filter_map(|l| l.trim().strip_prefix(self.line()));
        let raw = matches
            .next()
            .ok_or_else(|| invalid("CLASS did not report the requested quantity"))?;
        let raw = if self == Self::Drag {
            raw.strip_suffix(" Mpc")
                .ok_or_else(|| invalid("CLASS drag horizon lacks Mpc units"))?
        } else {
            raw
        };
        if matches.next().is_some()
            || !raw.split_once('.').is_some_and(|(a, b)| {
                !a.is_empty()
                    && a.bytes().chain(b.bytes()).all(|c| c.is_ascii_digit())
                    && b.len() == 6
            })
        {
            return Err(invalid(
                "unexpected CLASS numeric output or duplicate quantity",
            ));
        }
        let divisor = q_int(if self == Self::Drag { 1 } else { 100 });
        let value = q_from_str(raw).ok_or_else(|| invalid("invalid CLASS value"))? / &divisor;
        if value <= Q::zero() {
            return Err(invalid("CLASS returned a non-positive quantity"));
        }
        Ok((value, q_from_str("0.0000005").unwrap() / divisor))
    }
}

struct Output {
    binding: String,
    name: String,
    quantity: Quantity,
    error: Q,
}
struct Request {
    solver: Solver,
    ini: String,
    outputs: Vec<Output>,
}

fn literal<'a>(expr: &'a Expr, unit: &str) -> Result<&'a Decimal, RunnerError> {
    match &expr.kind {
        ExprKind::Number(n) if unit == "Dimensionless" => Ok(n),
        ExprKind::Quantity { value, unit: u }
            if u.factors.len() == 1 && u.factors[0].0.text == unit && u.factors[0].1 == 1 =>
        {
            Ok(value)
        }
        _ => Err(invalid(format!(
            "expected a nonnegative decimal literal in {unit}"
        ))),
    }
}

fn coordinate(expr: &Expr, params: &[&Param]) -> Result<String, RunnerError> {
    let value = if let ExprKind::Name(path) = &expr.kind {
        let name = path.dotted();
        let p = params
            .iter()
            .find(|p| p.name.text == name)
            .filter(|p| type_text(&p.ty) == "Dimensionless")
            .ok_or_else(|| {
                invalid(format!(
                    "backend coordinate `{name}` must be a local dimensionless singleton parameter"
                ))
            })?;
        let (lo, hi) = p
            .bounds
            .as_ref()
            .ok_or_else(|| invalid(format!("missing point bounds for `{name}`")))?;
        let a = literal(lo, "Dimensionless")?;
        let b = literal(hi, "Dimensionless")?;
        if q_from_decimal(a) != q_from_decimal(b) {
            return Err(invalid(format!(
                "backend coordinate `{name}` must have singleton bounds"
            )));
        }
        a
    } else {
        literal(expr, "Dimensionless")?
    };
    if value.exp10.unsigned_abs() > 100 || value.digits.len() > 64 {
        return Err(invalid("backend coordinate exceeds numeric input range"));
    }
    Ok(format!("{}e{}", value.digits, value.exp10))
}

impl Request {
    fn read(members: &[Spanned<Member>]) -> Result<Self, RunnerError> {
        let params = members
            .iter()
            .filter_map(|m| {
                if let Member::Param(p) = &m.node {
                    Some(p)
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        let mut request: Option<Self> = None;
        for p in &params {
            let Some(call) = &p.backend else { continue };
            let ExprKind::Call { callee, args } = &call.kind else {
                return Err(invalid("expected a named backend quantity call"));
            };
            let name = callee.dotted();
            let (solver, quantity) = match name.as_str() {
                "class.drag_horizon" => (Solver::Class, Quantity::Drag),
                "class.theta_star" => (Solver::Class, Quantity::ThetaStar),
                "class_ede.drag_horizon" => (Solver::Ede, Quantity::Drag),
                "class_ede.theta_s" => (Solver::Ede, Quantity::ThetaVisibility),
                _ => return Err(invalid(format!("unknown backend quantity `{name}`"))),
            };
            if type_text(&p.ty) != quantity.unit() || args.iter().any(|a| a.name.is_some()) {
                return Err(invalid(format!(
                    "{name} needs positional arguments and output type {}",
                    quantity.unit()
                )));
            }
            let (error, coords) = args
                .split_last()
                .ok_or_else(|| invalid("missing backend coordinates and discrepancy"))?;
            let error = q_from_decimal(literal(&error.value, quantity.unit())?)
                .filter(|q| q > &Q::zero())
                .ok_or_else(|| invalid("declare a positive absolute backend discrepancy"))?;
            let inputs = coords
                .iter()
                .map(|a| coordinate(&a.value, &params))
                .collect::<Result<Vec<_>, _>>()?;
            let ini = solver.config(&inputs)?;
            let r = request.get_or_insert_with(|| Self {
                solver,
                ini: ini.clone(),
                outputs: vec![],
            });
            if r.ini != ini || r.outputs.iter().any(|o| o.quantity == quantity) {
                return Err(invalid(
                    "declare each backend quantity once at one common cosmological point",
                ));
            }
            r.outputs.push(Output {
                binding: p.name.text.clone(),
                name,
                quantity,
                error,
            });
        }
        request.ok_or_else(|| {
            invalid("selected entry theory declares no explicit backend point bindings")
        })
    }
}

fn snapshot(src: &Path, dst: &Path, digest: &str) -> Result<(), RunnerError> {
    let bytes = fs::read(src)
        .map_err(|e| invalid(format!("cannot read backend input {}: {e}", src.display())))?;
    if sha256_hex(&bytes) != digest {
        return Err(invalid(format!(
            "SHA-256 mismatch for backend input {}",
            src.display()
        )));
    }
    fs::create_dir_all(dst.parent().unwrap())?;
    fs::write(dst, bytes)?;
    Ok(())
}

fn execute(dir: &Path) -> Result<String, RunnerError> {
    let log = dir.join("stdout");
    let mut child = Command::new(dir.join("class"))
        .arg("point.ini")
        .current_dir(dir)
        .env_clear()
        .env("OMP_NUM_THREADS", "1")
        .env("LC_ALL", "C")
        .stdin(Stdio::null())
        .stdout(fs::File::create(&log)?)
        .stderr(Stdio::null())
        .spawn()?;
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait()? {
            if !status.success() {
                return Err(invalid("CLASS rejected this cosmological point"));
            }
            break;
        }
        if start.elapsed() > Duration::from_secs(90) || log.metadata()?.len() > 65536 {
            let _ = child.kill();
            let _ = child.wait();
            return Err(invalid("CLASS exceeded its time or output limit"));
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    if log.metadata()?.len() > 65536 {
        return Err(invalid("CLASS exceeded its output limit"));
    }
    Ok(fs::read_to_string(log)?)
}

fn run(
    request: &Request,
    pin: ClassPin<'_>,
    disk: Option<&DiskMemo>,
    theory: &str,
) -> Result<BackendPoint, RunnerError> {
    let mut temporary = tempfile::Builder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        temporary.permissions(fs::Permissions::from_mode(0o700));
    }
    let tmp = temporary.tempdir()?;
    let exe = pin
        .executable
        .canonicalize()
        .map_err(|e| invalid(format!("CLASS executable unavailable: {e}")))?;
    let local = tmp.path().join("class");
    snapshot(&exe, &local, pin.sha256)?;
    fs::set_permissions(&local, fs::metadata(&exe)?.permissions())?;
    let mut data = BTreeMap::new();
    for (path, hash) in TABLES.iter().copied().chain([request.solver.bbn()]) {
        snapshot(
            &exe.parent().unwrap().join(path),
            &tmp.path().join(path),
            hash,
        )?;
        data.insert(path.to_owned(), hash.to_owned());
    }
    let version = request.solver.version();
    let key = sha256_hex(&serde_json::to_vec(&(
        request.solver.name(),
        request.solver.source_revision(),
        version,
        pin.sha256,
        &data,
        &request.ini,
        std::env::consts::OS,
        std::env::consts::ARCH,
    ))?);
    let cached = disk.and_then(|d| d.backend_output(&key));
    let log = match &cached {
        Some(log) => log.clone(),
        None => {
            fs::write(tmp.path().join("point.ini"), &request.ini)?;
            execute(tmp.path())?
        }
    };
    let versions: Vec<_> = log
        .lines()
        .filter_map(|l| l.strip_prefix("Running CLASS version "))
        .collect();
    if versions != [version] {
        return Err(invalid(format!("expected CLASS version {version}")));
    }
    if log.contains("WARNING: input line not used")
        || !log.contains("Computing thermodynamics using HyRec 2020")
    {
        return Err(invalid(
            "CLASS did not consume the full configuration with HyRec 2020",
        ));
    }
    if request.solver == Solver::Ede && !log.contains("peak f_EDE at log10z_c") {
        return Err(invalid("CLASS did not report the EDE solution"));
    }
    let mut quantities = BTreeMap::new();
    for output in &request.outputs {
        let (value, round) = output.quantity.parse(&log)?;
        quantities.insert(
            output.binding.clone(),
            BackendQuantity {
                quantity: output.name.clone(),
                unit: output.quantity.unit().into(),
                value: q_canonical(&value),
                print_error: q_canonical(&round),
                declared_error: q_canonical(&output.error),
            },
        );
    }
    if cached.is_none()
        && let Some(disk) = disk
    {
        disk.save_backend(&key, &log);
    }
    Ok(BackendPoint {
        backend: request.solver.name().into(),
        adapter_source_revision: request.solver.source_revision().into(),
        version: version.into(),
        tier: BackendTier::T3,
        trust: BackendTrust::BackendEvaluated,
        theory: theory.into(),
        executable_sha256: pin.sha256.into(),
        data_sha256: data,
        request_sha256: key,
        configuration: request.ini.clone(),
        quantities,
    })
}

fn members<'a>(
    parsed: &'a mut ParsedProgram,
    theory: &str,
) -> Result<&'a mut [Spanned<Member>], RunnerError> {
    parsed
        .entry_theory_members(theory)
        .ok_or_else(|| invalid("declare the selected point theory in the entry module"))
}

fn endpoint(q: &Q, unit: &str) -> Expr {
    let suffix = if unit == "Mpc" { " Mpc" } else { "" };
    let file = SourceFile::new(
        "backend endpoint",
        format!("{}{} / {}", q.numer(), suffix, q.denom()),
    );
    let (value, diagnostics) = parse_expr(&file);
    debug_assert!(diagnostics.is_empty());
    value
}

pub(super) fn audit(
    loaded: &mut LoadedProgram,
    theory: &str,
    scope: &str,
    pin: ClassPin<'_>,
    disk: Option<&DiskMemo>,
    memo: &CertificateSession,
) -> Result<Report, RunnerError> {
    if !loaded.workspace_locked {
        return Err(invalid(
            "backend point audits require a lockfile-pinned entry; run plumb lock",
        ));
    }
    let mut parsed = match ParsedProgram::read(
        std::slice::from_ref(&loaded.entry_file),
        &loaded.modules,
        true,
        &mut loaded.parses,
    ) {
        Ok(p) => p,
        Err(diags) => return Ok(crate::check::empty_report(diags)),
    };
    let request = Request::read(members(&mut parsed, theory)?)?;
    if !parsed.scope_allows_backend(scope, request.solver.name()) {
        return Err(invalid(format!(
            "frozen scope `{scope}` must authorize `backend {}`",
            request.solver.name()
        )));
    }
    let audit = Audit {
        theory,
        scope,
        witness: None,
        fixed: None,
        mode: AuditMode::BackendPoint,
    };
    let point = run(&request, pin, disk, theory)?;
    for m in members(&mut parsed, theory)? {
        let Member::Param(p) = &mut m.node else {
            continue;
        };
        if let Some(output) = point.quantities.get(&p.name.text) {
            let value = q_from_str(&output.value).unwrap();
            let radius = q_from_str(&output.declared_error).unwrap()
                + q_from_str(&output.print_error).unwrap();
            p.bounds = Some((
                endpoint(&(&value - &radius), &output.unit),
                endpoint(&(value + radius), &output.unit),
            ));
        }
    }
    let prepared = match parsed.prepare(&loaded.store, Some(&audit)) {
        Ok(p) => p,
        Err(diags) => return Ok(crate::check::empty_report(diags)),
    };
    let p = &prepared.program;
    let active = &p.resolved.theories[theory];
    for name in crate::evaluate::consistency::free_parameters(p, active) {
        if !point.quantities.contains_key(name) {
            return Err(invalid(format!(
                "backend point requires singleton bounds for `{name}`; a point cannot certify a parameter box"
            )));
        }
    }
    let mut report = lean::check_prepared(
        &prepared,
        &loaded.store,
        &loaded.workspace_root,
        &loaded.entry_file.name,
        Some(&audit),
        memo,
    );
    loaded.inputs_sha256 = sha256_hex(&serde_json::to_vec(&(&loaded.inputs_sha256, &point))?);
    report.backend_point = Some(point);
    Ok(report)
}
