use super::{
    BackendPin, BoltzmannPin, CambPin, RunnerError, camb, lean,
    memo::{BackendOutput, DiskMemo},
};
use crate::check::audit::AuditMode;
use crate::check::{ParsedProgram, Report, audit::Audit};
use crate::domain::verdict::{
    BackendPoint, BackendQuantity, BackendTier, BackendTrust, Disposition,
};
use crate::evaluate::linalg::CertificateSession;
use crate::evaluate::num::{Q, q_canonical, q_from_decimal, q_from_str, q_int};
use crate::evaluate::roles::bridges_of;
use crate::evidence::sha256_hex;
use crate::loader::LoadedProgram;
use crate::syntax::ast::{Decimal, Expr, ExprKind, Member, Param};
use crate::syntax::ir::{ResolvedProgram, ResolvedTheory, symbol_id};
use crate::syntax::parser::{parse_expr, type_text};
use crate::syntax::span::{SourceFile, Spanned};
use num_traits::Zero;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::Path,
    process::{Command, Stdio},
    time::{Duration, Instant},
};

mod version;

pub(super) fn invalid(detail: impl Into<String>) -> RunnerError {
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

const POINT_ENV: [(&str, &str); 2] = [("LC_ALL", "C"), ("OMP_NUM_THREADS", "1")];

#[derive(Clone, Copy)]
enum Solver<'a> {
    Class(BackendPin<'a>),
    Ede(BackendPin<'a>),
    Camb(CambPin<'a>),
}
impl<'a> Solver<'a> {
    fn for_binding(name: &str, pin: BoltzmannPin<'a>) -> Result<Self, RunnerError> {
        let backend = name.split_once('.').map_or(name, |(backend, _)| backend);
        match (backend, pin) {
            ("class", BoltzmannPin::Class(pin)) => Ok(Self::Class(pin)),
            ("class_ede", BoltzmannPin::Class(pin)) => Ok(Self::Ede(pin)),
            ("camb", BoltzmannPin::Camb(pin)) => Ok(Self::Camb(pin)),
            _ => Err(invalid(format!(
                "theory backend `{backend}` requires its matching executable option"
            ))),
        }
    }
    fn executable(self) -> BackendPin<'a> {
        match self {
            Self::Class(pin) | Self::Ede(pin) => pin,
            Self::Camb(pin) => pin.executable,
        }
    }
    fn name(self) -> &'static str {
        match self {
            Self::Class(_) => "class",
            Self::Ede(_) => "class_ede",
            Self::Camb(_) => "camb",
        }
    }
    fn adapter_source_revision(self) -> &'static str {
        match self {
            Self::Class(_) => "3ad9caf3f9425cc7d6e17298e82c5b7b61f7bee3",
            Self::Ede(_) => "5a131c91d657dd9a7c6364cc45b038710f8d0d97",
            Self::Camb(_) => camb::SOURCE_REVISION,
        }
    }
    fn tables(self) -> Vec<(&'static str, Option<&'a str>)> {
        let strict = self.executable().sha256.is_some();
        let bbn = match self {
            Self::Class(_) => (
                "external/bbn/sBBN_2025.dat",
                "321b3adc1ffd711d67be1f5a56948191a1121bf1e4864aa0212c4aa556ee670e",
            ),
            Self::Ede(_) => (
                "external/bbn/sBBN_2017.dat",
                "b72607a3a2f9134130cb2c09c0140d4f68c5916962e83fc6740a664bd5b69ea5",
            ),
            Self::Camb(pin) => {
                let (file, digest) = camb::HIGH_L_TEMPLATE;
                return vec![(file, pin.template_sha256.or(strict.then_some(digest)))];
            }
        };
        TABLES
            .iter()
            .copied()
            .chain([bbn])
            .map(|(path, digest)| (path, strict.then_some(digest)))
            .collect()
    }
    fn config(self, inputs: &[String], max_ell: Option<usize>) -> Result<String, RunnerError> {
        if matches!(self, Self::Camb(_)) {
            return camb::config(inputs, max_ell);
        }
        let common = "N_ncdm = 1\nm_ncdm = 0.06\nT_cmb = 2.7255\nYHe = BBN\nrecombination = HyRec\nbackground_verbose = 1\nthermodynamics_verbose = 1\nwrite_warnings = yes\nroot = point_\n";
        let (cosmology, mechanism) = match (self, inputs) {
            (Self::Class(_), [h, b, c, n, m]) => (
                (h, b, c),
                format!(
                    "base_path = .\nsBBN file = /external/bbn/sBBN_2025.dat\nhyrec_path = /external/HyRec2020/\nGalli_file = /external/heating/Galli_et_al_2013.dat\nreio_parametrization = reio_none\nN_ur = {n}\nvarying_fundamental_constants = instantaneous\nvarying_transition_redshift = 50\nvarying_me = {m}\n"
                ),
            ),
            (Self::Ede(_), [h, b, c, f, z, t]) => (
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum Quantity {
    Class(ClassQuantity),
    Camb(camb::Quantity),
}
impl Quantity {
    fn unit(self) -> &'static str {
        match self {
            Self::Class(ClassQuantity::Drag) => "Mpc",
            Self::Class(_) => "Dimensionless",
            Self::Camb(quantity) => quantity.unit(),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ClassQuantity {
    Drag,
    ThetaStar,
    ThetaVisibility,
}
impl ClassQuantity {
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
struct Request<'a> {
    solver: Solver<'a>,
    inputs: Vec<String>,
    input_values: Vec<Q>,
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

fn coordinate(expr: &Expr, params: &[&Param]) -> Result<(String, Q), RunnerError> {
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
    let exact = q_from_decimal(value)
        .ok_or_else(|| invalid("backend coordinate exceeds numeric input range"))?;
    Ok((format!("{}e{}", value.digits, value.exp10), exact))
}

impl<'a> Request<'a> {
    fn read(members: &[Spanned<Member>], pin: BoltzmannPin<'a>) -> Result<Self, RunnerError> {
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
            let mut quantity = match name.as_str() {
                "class.drag_horizon" | "class_ede.drag_horizon" => {
                    Quantity::Class(ClassQuantity::Drag)
                }
                "class.theta_star" => Quantity::Class(ClassQuantity::ThetaStar),
                "class_ede.theta_s" => Quantity::Class(ClassQuantity::ThetaVisibility),
                _ => Quantity::Camb(
                    camb::Quantity::named(&name)
                        .ok_or_else(|| invalid(format!("unknown backend quantity `{name}`")))?,
                ),
            };
            let solver = Solver::for_binding(&name, pin)?;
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
            let coords = if let Quantity::Camb(q) = &mut quantity {
                q.take_axis(coords)?
            } else {
                coords
            };
            let (inputs, input_values): (Vec<_>, Vec<_>) = coords
                .iter()
                .map(|a| coordinate(&a.value, &params))
                .collect::<Result<Vec<_>, _>>()?
                .into_iter()
                .unzip();
            let r = request.get_or_insert_with(|| Self {
                solver,
                inputs: inputs.clone(),
                input_values: input_values.clone(),
                outputs: vec![],
            });
            if r.solver.name() != solver.name()
                || r.inputs != inputs
                || r.outputs.iter().any(|o| o.quantity == quantity)
            {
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

fn snapshot(src: &Path, dst: &Path, expected: Option<&str>) -> Result<String, RunnerError> {
    let read_error = |e| invalid(format!("cannot read backend input {}: {e}", src.display()));
    if !fs::metadata(src).map_err(read_error)?.is_file() {
        return Err(invalid(format!(
            "backend input {} must be a file",
            src.display()
        )));
    }
    let bytes = fs::read(src).map_err(read_error)?;
    crate::domain::data::reject_lfs_pointer(&bytes)
        .map_err(|e| invalid(format!("backend input {}: {e}", src.display())))?;
    let digest = sha256_hex(&bytes);
    if let Some(expected) = expected
        && !digest.eq_ignore_ascii_case(expected)
    {
        return Err(invalid(format!(
            "SHA-256 mismatch for backend input {} (expected {expected}, got {digest})",
            src.display(),
        )));
    }
    fs::create_dir_all(dst.parent().unwrap())?;
    fs::write(dst, bytes)?;
    Ok(digest)
}

fn execute(dir: &Path, solver: Solver<'_>) -> Result<String, RunnerError> {
    let name = solver.name();
    let timeout = Duration::from_secs(if matches!(solver, Solver::Camb(_)) {
        300
    } else {
        90
    });
    let log = dir.join("stdout");
    let mut child = Command::new(dir.join(name))
        .arg("point.ini")
        .current_dir(dir)
        .env_clear()
        .envs(POINT_ENV)
        .stdin(Stdio::null())
        .stdout(fs::File::create(&log)?)
        .stderr(Stdio::null())
        .spawn()
        .map_err(|err| invalid(format!("cannot start {name} executable: {err}")))?;
    let start = Instant::now();
    loop {
        if let Some(status) = child.try_wait()? {
            if !status.success() {
                return Err(invalid(format!(
                    "{name} rejected this cosmological point ({status})"
                )));
            }
            break;
        }
        if start.elapsed() > timeout || log.metadata()?.len() > 65536 {
            let _ = child.kill();
            let _ = child.wait();
            return Err(invalid(format!("{name} exceeded its time or output limit")));
        }
        std::thread::sleep(Duration::from_millis(20));
    }
    if log.metadata()?.len() > 65536 {
        return Err(invalid(format!("{name} exceeded its output limit")));
    }
    Ok(fs::read_to_string(log)?)
}

fn snapshot_point(
    dir: &Path,
    solver: Solver<'_>,
) -> Result<(String, BTreeMap<String, String>), RunnerError> {
    let pin = solver.executable();
    let exe = pin
        .executable
        .canonicalize()
        .map_err(|e| invalid(format!("{} executable unavailable: {e}", solver.name())))?;
    let local = dir.join(solver.name());
    let executable_sha256 = snapshot(&exe, &local, pin.sha256)?;
    fs::set_permissions(&local, fs::metadata(&exe)?.permissions())?;
    let mut data = BTreeMap::new();
    for (path, expected) in solver.tables() {
        let digest = snapshot(&exe.parent().unwrap().join(path), &dir.join(path), expected)?;
        data.insert(path.to_owned(), digest);
    }
    Ok((executable_sha256, data))
}

fn run(
    request: &Request<'_>,
    disk: Option<&DiskMemo>,
    theory: &str,
) -> Result<BackendPoint, RunnerError> {
    let max_ell = request
        .outputs
        .iter()
        .filter_map(|output| match output.quantity {
            Quantity::Camb(quantity) => quantity.ell(),
            _ => None,
        })
        .max();
    let solver = request.solver;
    let ini = solver.config(&request.inputs, max_ell)?;
    let camb_run = matches!(solver, Solver::Camb(_));
    let mut temporary = tempfile::Builder::new();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        temporary.permissions(fs::Permissions::from_mode(0o700));
    }
    let tmp = temporary.tempdir()?;
    let (executable_sha256, data) = snapshot_point(tmp.path(), solver)?;
    // The executable bytes identify the solver before its reported version is available.
    let key = sha256_hex(&serde_json::to_vec(&(
        solver.name(),
        solver.adapter_source_revision(),
        &executable_sha256,
        &data,
        &ini,
        std::env::consts::OS,
        std::env::consts::ARCH,
        POINT_ENV,
    ))?);
    let cached = disk.and_then(|d| d.backend_output(&key));
    let cache_hit = cached.is_some();
    let raw = match cached {
        Some(raw) => raw,
        None => {
            fs::write(tmp.path().join("point.ini"), &ini)?;
            let stdout = execute(tmp.path(), solver)?;
            let camb = if camb_run {
                Some(camb::Output::read(tmp.path(), max_ell.is_some())?)
            } else {
                None
            };
            BackendOutput { stdout, camb }
        }
    };
    let (camb, version) = if let Some(output) = &raw.camb {
        let point = camb::Point::parse(output, &raw.stdout, &ini)?;
        let version = point.version;
        (Some(point), version)
    } else {
        (None, validate_class_output(solver, &raw.stdout)?)
    };
    let mut quantities = BTreeMap::new();
    for output in &request.outputs {
        let (value, round) = match output.quantity {
            Quantity::Camb(q) => camb
                .as_ref()
                .ok_or_else(|| invalid("missing CAMB point output"))?
                .quantity(q)?,
            Quantity::Class(q) => q.parse(&raw.stdout)?,
        };
        quantities.insert(
            output.binding.clone(),
            BackendQuantity {
                quantity: match output.quantity {
                    Quantity::Camb(q) if let Some(ell) = q.ell() => {
                        format!("{}[{ell}]", output.name)
                    }
                    _ => output.name.clone(),
                },
                unit: output.quantity.unit().into(),
                value: q_canonical(&value),
                print_error: q_canonical(&round),
                declared_error: q_canonical(&output.error),
            },
        );
    }
    if !cache_hit && let Some(disk) = disk {
        disk.save_backend(&key, &raw);
    }
    Ok(BackendPoint {
        backend: request.solver.name().into(),
        adapter_source_revision: solver.adapter_source_revision().into(),
        version: version.into(),
        tier: BackendTier::T3,
        trust: BackendTrust::BackendEvaluated,
        theory: theory.into(),
        executable_sha256,
        data_sha256: data,
        request_sha256: key,
        configuration: ini,
        quantities,
    })
}

pub(super) fn reported_version<'a>(
    backend: &str,
    raw: Option<&'a str>,
) -> Result<&'a str, RunnerError> {
    raw.map(str::trim)
        .filter(|version| {
            let release = version.strip_prefix(['v', 'V']).unwrap_or(version);
            version.len() <= 128
                && release.split_once('.').is_some_and(|(major, rest)| {
                    !major.is_empty()
                        && major.bytes().all(|byte| byte.is_ascii_digit())
                        && rest.as_bytes().first().is_some_and(u8::is_ascii_digit)
                        && rest.split(['.', '-', '+', '_']).all(|part| {
                            !part.is_empty()
                                && part.bytes().all(|byte| byte.is_ascii_alphanumeric())
                        })
                })
        })
        .ok_or_else(|| invalid(format!("missing or malformed {backend} version")))
}

fn validate_class_output<'a>(solver: Solver<'_>, log: &'a str) -> Result<&'a str, RunnerError> {
    let version = reported_version("CLASS", version::header(log).map_err(invalid)?)?;
    if log.contains("WARNING: input line not used")
        || !log.contains("Computing thermodynamics using HyRec 2020")
    {
        return Err(invalid(
            "CLASS did not consume the full configuration with HyRec 2020",
        ));
    }
    if matches!(solver, Solver::Ede(_)) && !log.contains("peak f_EDE at log10z_c") {
        return Err(invalid("CLASS did not report the EDE solution"));
    }
    Ok(version)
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
    let suffix = if unit == "Dimensionless" {
        String::new()
    } else {
        format!(" {unit}")
    };
    let file = SourceFile::new(
        "backend endpoint",
        format!("{}{} / {}", q.numer(), suffix, q.denom()),
    );
    let (value, diagnostics) = parse_expr(&file);
    debug_assert!(diagnostics.is_empty());
    value
}

const STANDARD_RECOMBINATION: (&str, &str) = (
    "std.cosmology.recombination",
    "ontology.standard_bbn_recombination",
);
const STANDARD_NEUTRINOS_3046: (&str, &str) = (
    "std.cosmology.recombination",
    "ontology.standard_neutrinos_neff3046",
);
const EARLY_CMB_COMPRESSION: (&str, &str) = (
    "std.cosmology.cmb.early_lcdm",
    "regime.early_cmb_compression",
);

fn validate_class_premises(
    request: &Request<'_>,
    resolved: &ResolvedProgram,
    active: &ResolvedTheory,
    report: Option<&Report>,
) -> Result<(), RunnerError> {
    if !matches!(request.solver, Solver::Class(_)) {
        return Ok(());
    }
    let [_, _, _, n_ur, me] = request.input_values.as_slice() else {
        return Ok(());
    };
    let mut claimed = BTreeSet::new();
    for t in resolved.theory_chain(active) {
        claimed.extend(t.grants.iter().map(|g| symbol_id(resolved, &g.dotted())));
        claimed.extend(
            bridges_of(resolved, t)
                .into_iter()
                .flat_map(|b| b.grants.iter())
                .map(|g| symbol_id(resolved, &g.dotted())),
        );
    }
    if let Some(report) = report {
        for finding in report.findings.values() {
            if matches!(finding.disposition, Disposition::Evaluated { .. }) {
                claimed.extend(
                    finding
                        .assumptions
                        .assumptions
                        .keys()
                        .map(|id| symbol_id(resolved, id)),
                );
            }
        }
    }
    let has = |(module, name): (&str, &str)| claimed.contains(&(module.into(), name.into()));
    let one = q_int(1);
    let n_ur_3046 = q_from_str("2.0328").unwrap();
    let n_ur_3044 = q_from_str("2.0308").unwrap();
    if me != &one && (has(STANDARD_RECOMBINATION) || has(EARLY_CMB_COMPRESSION)) {
        return Err(invalid(
            "CLASS point with varying_me != 1 contradicts standard recombination or early-LCDM compression premises",
        ));
    }
    if n_ur != &n_ur_3046 && has(STANDARD_NEUTRINOS_3046) {
        return Err(invalid(
            "CLASS point with N_ur != 2.0328 contradicts ontology.standard_neutrinos_neff3046",
        ));
    }
    if n_ur != &n_ur_3046
        && n_ur != &n_ur_3044
        && (has(STANDARD_RECOMBINATION) || has(EARLY_CMB_COMPRESSION))
    {
        return Err(invalid(
            "CLASS point with non-standard N_ur contradicts standard BBN/recombination or early-LCDM compression premises",
        ));
    }
    Ok(())
}

pub(super) fn audit(
    loaded: &mut LoadedProgram,
    theory: &str,
    scope: &str,
    pin: BoltzmannPin<'_>,
    disk: Option<&DiskMemo>,
    memo: &CertificateSession,
) -> Result<Report, RunnerError> {
    let mut parsed = match ParsedProgram::read(
        std::slice::from_ref(&loaded.entry_file),
        &loaded.modules,
        true,
        &mut loaded.parses,
    ) {
        Ok(p) => p,
        Err(diags) => return Ok(crate::check::empty_report(diags)),
    };
    let request = Request::read(members(&mut parsed, theory)?, pin)?;
    let unauthorized = match parsed.unauthorized_backend_scope(scope, request.solver.name()) {
        Ok(unauthorized) => unauthorized,
        Err(diags) => return Ok(crate::check::empty_report(diags)),
    };
    if let Some(scope) = unauthorized {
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
    let point = run(&request, disk, theory)?;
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
    validate_class_premises(&request, &p.resolved, active, None)?;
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
    validate_class_premises(&request, &p.resolved, active, Some(&report))?;
    loaded.inputs_sha256 = sha256_hex(&serde_json::to_vec(&(&loaded.inputs_sha256, &point))?);
    report.backend_point = Some(point);
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reio_none_is_specific_to_public_class() {
        let pin = BackendPin {
            executable: Path::new("class"),
            sha256: None,
        };
        let class = ["0.672512", "0.02223208", "0.11984693", "2.0328", "1"].map(String::from);
        let ede = ["0.7087", "0.022606", "0.12736", "0.09", "3.54", "2.76"].map(String::from);
        let class = Solver::Class(pin).config(&class, None).unwrap();
        let ede = Solver::Ede(pin).config(&ede, None).unwrap();
        assert!(
            class
                .lines()
                .any(|line| line == "reio_parametrization = reio_none")
        );
        assert!(!ede.contains("reio_parametrization"));
    }
}
