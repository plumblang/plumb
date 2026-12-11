use super::{
    RunnerError,
    class::{invalid, reported_version},
};
use num_traits::{ToPrimitive, Zero};
use plumb_evaluate::num::{Q, q_canonical, q_from_decimal, q_from_str, q_int, q_pow_i32, q_rat};
use plumb_syntax::ast::{Arg, ExprKind};
use plumb_syntax::lower::MULTIPOLES;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    io::Read,
    path::Path,
};

pub(super) const SOURCE_REVISION: &str = "53c1f1c0208f75223cf3da2b163187deb7310f42";
pub(super) const HIGH_L_TEMPLATE: (&str, &str) = (
    "HighLExtrapTemplate_lenspotentialCls.dat",
    "506ddef3d81ae0b5e62b675742c87f0de09fa2b39a31fdebf3091d3e0197c44f",
);

/// A CAMB spectrum output file.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[doc(hidden)]
pub enum SpectrumFile {
    /// `lensed_output_file`: `L TT EE BB TE`, lensed.
    Lensed,
    /// `lens_potential_output_file`: `L TT EE BB TE PP TP EP`, unlensed.
    LensPotential,
}

impl SpectrumFile {
    fn output(self) -> &'static str {
        match self {
            Self::Lensed => "point_lensed.dat",
            Self::LensPotential => "point_lenspotential.dat",
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Lensed => "lensed spectrum",
            Self::LensPotential => "lens potential spectrum",
        }
    }

    fn columns(self) -> &'static [&'static str] {
        match self {
            Self::Lensed => &["TT", "EE", "BB", "TE"],
            Self::LensPotential => &["TT", "EE", "BB", "TE", "PP", "TP", "EP"],
        }
    }

    fn nonnegative_columns(self) -> &'static [usize] {
        match self {
            Self::Lensed => &[0, 1, 2],
            // Only PP is read here. The other powers are unlensed interpolants,
            // including EE which can cross zero in CAMB's high-L damping tail.
            Self::LensPotential => &[4],
        }
    }

    // Rows of about 67 and 112 bytes, through L = 10000 and a sparse tail.
    fn byte_limit(self) -> u64 {
        match self {
            Self::Lensed => 1024 * 1024,
            Self::LensPotential => 2 * 1024 * 1024,
        }
    }
}

/// The CAMB spectrum file and its column after `L` that a binding reads.
#[doc(hidden)]
pub fn spectrum_column(name: &str) -> Option<(SpectrumFile, usize)> {
    match name {
        "camb.lensed_tt" => Some((SpectrumFile::Lensed, 0)),
        "camb.lensed_ee" => Some((SpectrumFile::Lensed, 1)),
        "camb.lensed_te" => Some((SpectrumFile::Lensed, 3)),
        "camb.lens_potential_pp" => Some((SpectrumFile::LensPotential, 4)),
        _ => None,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Quantity {
    Drag,
    ThetaAtRecombination,
    Spectrum {
        file: SpectrumFile,
        column: usize,
        ell: usize,
    },
}

impl Quantity {
    pub(super) fn named(name: &str) -> Option<Self> {
        match name {
            "camb.drag_horizon" => Some(Self::Drag),
            "camb.theta_s" => Some(Self::ThetaAtRecombination),
            _ => {
                let (file, column) = spectrum_column(name)?;
                Some(Self::Spectrum {
                    file,
                    column,
                    ell: 0,
                })
            }
        }
    }

    pub(super) fn unit(self) -> &'static str {
        match self {
            Self::Drag => "Mpc",
            Self::ThetaAtRecombination => "rad",
            Self::Spectrum { .. } => "Dimensionless",
        }
    }

    pub(super) fn take_axis<'a>(&mut self, coords: &'a [Arg]) -> Result<&'a [Arg], RunnerError> {
        let Self::Spectrum { ell, .. } = self else {
            return Ok(coords);
        };
        let Some((arg, cosmology)) = coords.split_last() else {
            return Err(invalid("missing CAMB spectrum multipole"));
        };
        let ExprKind::Number(n) = &arg.value.kind else {
            return Err(invalid(
                "CAMB spectrum multipole must be an integer literal",
            ));
        };
        *ell = q_from_decimal(n)
            .filter(Q::is_integer)
            .and_then(|n| n.to_i64())
            .filter(|n| MULTIPOLES.contains(n))
            .and_then(|n| n.to_usize())
            .ok_or_else(|| invalid("CAMB spectrum multipole must be an integer in [2, 9000]"))?;
        Ok(cosmology)
    }

    pub(super) fn ell(self) -> Option<usize> {
        match self {
            Self::Spectrum { ell, .. } => Some(ell),
            _ => None,
        }
    }

    pub(super) fn spectrum(self) -> Option<SpectrumFile> {
        match self {
            Self::Spectrum { file, .. } => Some(file),
            _ => None,
        }
    }
}

pub(super) fn config(
    inputs: &[String],
    spectra: &BTreeSet<SpectrumFile>,
) -> Result<String, RunnerError> {
    let [
        h,
        baryons,
        cdm,
        neff,
        degeneracy,
        density,
        helium,
        amplitude,
        slope,
        optical_depth,
    ] = inputs
    else {
        return Err(invalid(
            "CAMB needs h, omega_b, omega_cdm, N_eff, massive neutrino degeneracy, omega_nu, Y_He, A_s, n_s and tau",
        ));
    };
    let [
        h_value,
        ombh2,
        omch2,
        n_eff,
        g_nu,
        omnuh2,
        y_he,
        a_s,
        n_s,
        tau,
    ] = [
        h,
        baryons,
        cdm,
        neff,
        degeneracy,
        density,
        helium,
        amplitude,
        slope,
        optical_depth,
    ]
    .map(|s| q_from_str(s).unwrap());
    if h_value <= Q::zero()
        || ombh2 <= Q::zero()
        || omch2 <= Q::zero()
        || g_nu <= Q::zero()
        || g_nu > n_eff
        || omnuh2 <= Q::zero()
        || y_he >= q_int(1)
        || a_s <= Q::zero()
        || n_s <= Q::zero()
        || tau <= Q::zero()
        || tau >= q_int(1)
    {
        return Err(invalid(
            "CAMB coordinates are outside the adapter's physical input domain",
        ));
    }
    let massless = n_eff - g_nu;
    let hubble = decimal(h, 2);
    let massless = if massless.is_zero() {
        "0".to_owned()
    } else {
        // A decimal difference needs the finer of the two input scales.
        let exponent = |s: &str| s.split_once('e').unwrap().1.parse::<i32>().unwrap();
        let scale = exponent(neff).min(exponent(degeneracy));
        let mantissa = massless / q_pow_i32(&q_int(10), scale).unwrap();
        format!("{}e{scale}", q_canonical(&mantissa))
    };
    // Spectra apply DR6-ACT-lite 880eacb4 yamls/theories/camb.yaml (lens_potential_accuracy = 8,
    // lens_margin = 2050, lAccuracyBoost = 1.2, DoLateRadTruncation = False) to the
    // multipole limit of 9000, as Python set_for_lmax would.
    let (lensing, accuracy) = if !spectra.is_empty() {
        (
            "do_lensing = T\n\
             do_nonlinear = 2\n\
             halofit_version = 9\n\
             l_max_scalar = 11050\n\
             k_eta_max_scalar = 144000\n",
            "l_accuracy_boost = 1.2\n\
             do_late_rad_truncation = F\n",
        )
    } else {
        (
            "do_lensing = F\n\
             do_nonlinear = 0\n\
             l_max_scalar = 300\n\
             k_eta_max_scalar = 750\n",
            "l_accuracy_boost = 1\n",
        )
    };
    let template = HIGH_L_TEMPLATE.0;
    let lens_potential = if spectra.contains(&SpectrumFile::LensPotential) {
        "# camb.lens_potential_pp gives dimensionless [L*(L+1)]^2*C_L^phiphi/(2*pi).\n\
         lens_potential_output_file = lenspotential.dat\n"
    } else {
        ""
    };
    Ok(format!(
        "# camb.drag_horizon gives the comoving sound horizon at drag in Mpc.\n\
         # camb.theta_s gives the angle in radians at z_star, where optical depth excluding reionization reaches one.\n\
         # CLASS theta_s uses peak visibility. CLASS theta_star uses the thermodynamics table crossing.\n\
         # camb.lensed_tt/ee/te give dimensionless D_ell = ell*(ell+1)*C_ell/(2*pi).\n\
         # Lensing, when enabled, uses HMcode 2020 nonlinear matter power at DR6-ACT-lite accuracy settings.\n\
         output_root = point\n\
         feedback_level = 1\n\
         number_of_threads = 1\n\
         derived_parameters = T\n\
         get_scalar_cls = T\n\
         get_vector_cls = F\n\
         get_tensor_cls = F\n\
         get_transfer = F\n\
         {lensing}\
         highL_unlensed_cl_template = {template}\n\
         scalar_output_file =\n\
         scalar_covariance_output_file =\n\
         lensed_output_file = lensed.dat\n\
         {lens_potential}\
         output_file_headers = T\n\
         CMB_outputscale = 1\n\
         hubble = {hubble}\n\
         use_physical = T\n\
         ombh2 = {baryons}\n\
         omch2 = {cdm}\n\
         omk = 0\n\
         w = -1\n\
         wa = 0\n\
         temp_cmb = 2.7255\n\
         helium_fraction = {helium}\n\
         massless_neutrinos = {massless}\n\
         massive_neutrinos = 1\n\
         nu_mass_eigenstates = 1\n\
         share_delta_neff = F\n\
         nu_mass_degeneracies = {degeneracy}\n\
         omnuh2 = {density}\n\
         recombination_model = Recfast\n\
         reionization = T\n\
         accurate_reionization = T\n\
         re_use_optical_depth = T\n\
         re_optical_depth = {optical_depth}\n\
         initial_condition = 1\n\
         pivot_scalar = 0.05\n\
         scalar_amp(1) = {amplitude}\n\
         scalar_spectral_index(1) = {slope}\n\
         accuracy_boost = 1\n\
         {accuracy}"
    ))
}

fn decimal(input: &str, exponent_offset: i32) -> String {
    let (digits, exponent) = input.split_once('e').unwrap();
    format!(
        "{digits}e{}",
        exponent.parse::<i32>().unwrap() + exponent_offset
    )
}

type Printed = (Q, Q);

fn parse_number(raw: &str, fixed_places: Option<usize>) -> Option<Printed> {
    let (mantissa, exponent) = match fixed_places {
        Some(_) => (raw, 0),
        None => {
            let (mantissa, exponent) = raw.split_once('E')?;
            (mantissa, exponent.parse::<i32>().ok()?)
        }
    };
    let unsigned = mantissa.strip_prefix('-').unwrap_or(mantissa);
    let (whole, fractional) = unsigned.split_once('.')?;
    let places = fixed_places.unwrap_or(6);
    if whole.is_empty()
        || whole.len() > 12
        || fractional.len() != places
        || !whole
            .bytes()
            .chain(fractional.bytes())
            .all(|b| b.is_ascii_digit())
        || exponent.unsigned_abs() > 100
    {
        return None;
    }
    let value = q_from_str(raw)?;
    let radius = q_pow_i32(&q_int(10), exponent - places as i32)? * q_rat(1, 2);
    Some((value, radius))
}

fn read_output(dir: &Path, file: &str, limit: u64) -> Result<String, RunnerError> {
    let path = dir.join(file);
    let handle =
        fs::File::open(path).map_err(|e| invalid(format!("CAMB did not write {file}: {e}")))?;
    let mut bytes = Vec::new();
    handle.take(limit + 1).read_to_end(&mut bytes)?;
    if bytes.len() as u64 > limit {
        return Err(invalid(format!("CAMB exceeded the {file} output limit")));
    }
    String::from_utf8(bytes).map_err(|_| invalid(format!("CAMB {file} is not UTF-8")))
}

fn ini_values(contents: &str) -> Result<BTreeMap<&str, &str>, RunnerError> {
    let mut config = BTreeMap::new();
    for line in contents.lines().map(str::trim) {
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let (key, value) = line
            .split_once('=')
            .ok_or_else(|| invalid("malformed backend point configuration"))?;
        if config.insert(key.trim(), value.trim()).is_some() {
            return Err(invalid("duplicate backend point configuration key"));
        }
    }
    Ok(config)
}

#[derive(serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
#[doc(hidden)]
pub struct Output {
    params: String,
    lensed: Option<String>,
    lens_potential: Option<String>,
}

impl Output {
    pub(super) fn read(dir: &Path, spectra: &BTreeSet<SpectrumFile>) -> Result<Self, RunnerError> {
        let read = |file: SpectrumFile| {
            spectra
                .contains(&file)
                .then(|| read_output(dir, file.output(), file.byte_limit()))
                .transpose()
        };
        Ok(Self {
            params: read_output(dir, "point_params.ini", 65_536)?,
            lensed: read(SpectrumFile::Lensed)?,
            lens_potential: read(SpectrumFile::LensPotential)?,
        })
    }
}

pub(super) struct Point<'a> {
    pub(super) version: &'a str,
    stdout: &'a str,
    spectra: BTreeMap<SpectrumFile, Vec<Vec<Printed>>>,
}

impl<'a> Point<'a> {
    pub(super) fn parse(
        output: &'a Output,
        stdout: &'a str,
        request: &str,
    ) -> Result<Self, RunnerError> {
        let used = ini_values(&output.params)?;
        let version = reported_version("CAMB", used.get("version_check").copied())?;
        for (setting, value) in ini_values(request)? {
            if !value.is_empty() && used.get(setting).copied() != Some(value) {
                return Err(invalid(format!(
                    "CAMB did not consume requested setting {setting}"
                )));
            }
        }
        let mut spectra = BTreeMap::new();
        for (file, text) in [
            (SpectrumFile::Lensed, &output.lensed),
            (SpectrumFile::LensPotential, &output.lens_potential),
        ] {
            if let Some(text) = text {
                spectra.insert(file, read_spectrum(text, file)?);
            }
        }
        Ok(Self {
            version,
            stdout,
            spectra,
        })
    }

    pub(super) fn quantity(&self, quantity: Quantity) -> Result<Printed, RunnerError> {
        let (key, places, scale) = match quantity {
            Quantity::Drag => ("r_s(zdrag)/Mpc", 2, 1),
            Quantity::ThetaAtRecombination => ("100*theta", 6, 100),
            Quantity::Spectrum { file, column, ell } => {
                return self
                    .spectra
                    .get(&file)
                    .and_then(|rows| rows.get(ell - 2))
                    .map(|row| row[column].clone())
                    .ok_or_else(|| {
                        invalid(format!("CAMB did not report {} at ell={ell}", file.label()))
                    });
            }
        };
        let mut values = self.stdout.lines().filter_map(|line| {
            let (name, value) = line.split_once('=')?;
            (name.trim() == key).then_some(value.trim())
        });
        let (value, radius) = values
            .next()
            .and_then(|raw| parse_number(raw, Some(places)))
            .filter(|(value, _)| value > &Q::zero())
            .ok_or_else(|| invalid(format!("CAMB did not report a valid {key}")))?;
        if values.next().is_some() {
            return Err(invalid(format!("CAMB reported {key} more than once")));
        }
        Ok((value / q_int(scale), radius / q_int(scale)))
    }
}

// CAMB writes the lens potential file densely through L = 10000, then every
// hundredth multipole with L printed as a real; only L = 2..9000 is read.
fn read_spectrum(text: &str, file: SpectrumFile) -> Result<Vec<Vec<Printed>>, RunnerError> {
    let label = file.label();
    let mut lines = text.lines();
    if !lines.next().is_some_and(|line| {
        line.split_whitespace()
            .eq(["#", "L"].into_iter().chain(file.columns().iter().copied()))
    }) {
        return Err(invalid(format!("unexpected CAMB {label} columns")));
    }
    let multipoles = (*MULTIPOLES.end() - 1) as usize;
    lines
        .take(multipoles)
        .enumerate()
        .map(|(index, line)| {
            let mut fields = line.split_whitespace();
            if fields.next().and_then(|s| s.parse::<usize>().ok()) != Some(index + 2) {
                return Err(invalid(format!(
                    "CAMB {label} is missing multipole {}",
                    index + 2
                )));
            }
            let row: Vec<_> = fields
                .map(|s| parse_number(s, None))
                .collect::<Option<_>>()
                .ok_or_else(|| invalid(format!("malformed CAMB {label} value")))?;
            if row.len() != file.columns().len() {
                return Err(invalid(format!("malformed CAMB {label} row")));
            }
            if file
                .nonnegative_columns()
                .iter()
                .any(|&c| row[c].0 < Q::zero())
            {
                return Err(invalid("CAMB returned negative auto-spectrum power"));
            }
            Ok(row)
        })
        .collect()
}
