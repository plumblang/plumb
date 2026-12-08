use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Dimension {
    Dimensionless,
    Length,
    Time,
    Mass,
    Energy,
    Frequency,
    Magnitude,
    Temperature,
    Angle,
    Current,
    Charge,
    Amount,
    Force,
    Power,
    Pressure,
    Area,
    SpectralFluxDensity,
    ElectricPotential,
    Resistance,
    MagneticFluxDensity,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UnitDef {
    pub symbol: &'static str,
    pub dimension: Dimension,
    pub description: &'static str,
}

// Explicit closed symbol table (no automatic SI-prefix parsing so `m`, `mag`, `Mpc`, `MHz` never collide).
pub const KNOWN_UNITS: &[UnitDef] = &[
    UnitDef {
        symbol: "1",
        dimension: Dimension::Dimensionless,
        description: "dimensionless unity",
    },
    UnitDef {
        symbol: "m",
        dimension: Dimension::Length,
        description: "metre",
    },
    UnitDef {
        symbol: "km",
        dimension: Dimension::Length,
        description: "kilometre",
    },
    UnitDef {
        symbol: "um",
        dimension: Dimension::Length,
        description: "micrometre",
    },
    UnitDef {
        symbol: "nm",
        dimension: Dimension::Length,
        description: "nanometre",
    },
    UnitDef {
        symbol: "cm",
        dimension: Dimension::Length,
        description: "centimetre",
    },
    UnitDef {
        symbol: "mm",
        dimension: Dimension::Length,
        description: "millimetre",
    },
    UnitDef {
        symbol: "fm",
        dimension: Dimension::Length,
        description: "femtometre",
    },
    UnitDef {
        symbol: "AU",
        dimension: Dimension::Length,
        description: "astronomical unit",
    },
    UnitDef {
        symbol: "pc",
        dimension: Dimension::Length,
        description: "parsec",
    },
    UnitDef {
        symbol: "kpc",
        dimension: Dimension::Length,
        description: "kiloparsec",
    },
    UnitDef {
        symbol: "Mpc",
        dimension: Dimension::Length,
        description: "megaparsec",
    },
    UnitDef {
        symbol: "s",
        dimension: Dimension::Time,
        description: "second",
    },
    UnitDef {
        symbol: "ms",
        dimension: Dimension::Time,
        description: "millisecond",
    },
    UnitDef {
        symbol: "us",
        dimension: Dimension::Time,
        description: "microsecond",
    },
    UnitDef {
        symbol: "ns",
        dimension: Dimension::Time,
        description: "nanosecond",
    },
    UnitDef {
        symbol: "d",
        dimension: Dimension::Time,
        description: "day (86400 s)",
    },
    UnitDef {
        symbol: "yr",
        dimension: Dimension::Time,
        description: "Julian year (31557600 s)",
    },
    UnitDef {
        symbol: "Gyr",
        dimension: Dimension::Time,
        description: "gigayear (1e9 Julian years)",
    },
    UnitDef {
        symbol: "Hz",
        dimension: Dimension::Frequency,
        description: "hertz",
    },
    UnitDef {
        symbol: "kHz",
        dimension: Dimension::Frequency,
        description: "kilohertz",
    },
    UnitDef {
        symbol: "MHz",
        dimension: Dimension::Frequency,
        description: "megahertz",
    },
    UnitDef {
        symbol: "GHz",
        dimension: Dimension::Frequency,
        description: "gigahertz",
    },
    UnitDef {
        symbol: "kg",
        dimension: Dimension::Mass,
        description: "kilogram",
    },
    UnitDef {
        symbol: "g",
        dimension: Dimension::Mass,
        description: "gram",
    },
    UnitDef {
        symbol: "Msun",
        dimension: Dimension::Mass,
        description: "nominal solar mass: IAU 2015 B3 (GM)_sun = 1.3271244e20 m^3/s^2 over the CODATA 2022 G = 6.67430e-11 m^3/kg/s^2",
    },
    UnitDef {
        symbol: "J",
        dimension: Dimension::Energy,
        description: "joule",
    },
    UnitDef {
        symbol: "erg",
        dimension: Dimension::Energy,
        description: "erg (1e-7 J)",
    },
    UnitDef {
        symbol: "eV",
        dimension: Dimension::Energy,
        description: "electronvolt",
    },
    UnitDef {
        symbol: "meV",
        dimension: Dimension::Energy,
        description: "millielectronvolt",
    },
    UnitDef {
        symbol: "keV",
        dimension: Dimension::Energy,
        description: "kiloelectronvolt",
    },
    UnitDef {
        symbol: "MeV",
        dimension: Dimension::Energy,
        description: "megaelectronvolt",
    },
    UnitDef {
        symbol: "GeV",
        dimension: Dimension::Energy,
        description: "gigaelectronvolt",
    },
    UnitDef {
        symbol: "TeV",
        dimension: Dimension::Energy,
        description: "teraelectronvolt",
    },
    UnitDef {
        symbol: "mag",
        dimension: Dimension::Magnitude,
        description: "astronomical magnitude",
    },
    UnitDef {
        symbol: "K",
        dimension: Dimension::Temperature,
        description: "kelvin",
    },
    UnitDef {
        symbol: "mK",
        dimension: Dimension::Temperature,
        description: "millikelvin",
    },
    UnitDef {
        symbol: "arcsec",
        dimension: Dimension::Angle,
        description: "arcsecond",
    },
    UnitDef {
        symbol: "mas",
        dimension: Dimension::Angle,
        description: "milliarcsecond",
    },
    UnitDef {
        symbol: "uas",
        dimension: Dimension::Angle,
        description: "microarcsecond",
    },
    UnitDef {
        symbol: "deg",
        dimension: Dimension::Angle,
        description: "degree (3600 arcsec)",
    },
    UnitDef {
        symbol: "rad",
        dimension: Dimension::Angle,
        description: "radian (648000/pi arcsec)",
    },
    UnitDef {
        symbol: "N",
        dimension: Dimension::Force,
        description: "newton",
    },
    UnitDef {
        symbol: "W",
        dimension: Dimension::Power,
        description: "watt",
    },
    UnitDef {
        symbol: "Pa",
        dimension: Dimension::Pressure,
        description: "pascal",
    },
    UnitDef {
        symbol: "A",
        dimension: Dimension::Current,
        description: "ampere",
    },
    UnitDef {
        symbol: "C",
        dimension: Dimension::Charge,
        description: "coulomb",
    },
    UnitDef {
        symbol: "V",
        dimension: Dimension::ElectricPotential,
        description: "volt",
    },
    UnitDef {
        symbol: "Ohm",
        dimension: Dimension::Resistance,
        description: "ohm",
    },
    UnitDef {
        symbol: "T",
        dimension: Dimension::MagneticFluxDensity,
        description: "tesla",
    },
    UnitDef {
        symbol: "gauss",
        dimension: Dimension::MagneticFluxDensity,
        description: "gauss (1e-4 T)",
    },
    UnitDef {
        symbol: "barn",
        dimension: Dimension::Area,
        description: "barn (1e-28 m^2)",
    },
    UnitDef {
        symbol: "mbarn",
        dimension: Dimension::Area,
        description: "millibarn (1e-31 m^2)",
    },
    UnitDef {
        symbol: "ubarn",
        dimension: Dimension::Area,
        description: "microbarn (1e-34 m^2)",
    },
    UnitDef {
        symbol: "nbarn",
        dimension: Dimension::Area,
        description: "nanobarn (1e-37 m^2)",
    },
    UnitDef {
        symbol: "pbarn",
        dimension: Dimension::Area,
        description: "picobarn (1e-40 m^2)",
    },
    UnitDef {
        symbol: "fbarn",
        dimension: Dimension::Area,
        description: "femtobarn (1e-43 m^2)",
    },
    UnitDef {
        symbol: "Jy",
        dimension: Dimension::SpectralFluxDensity,
        description: "jansky (1e-26 W/m^2/Hz)",
    },
    UnitDef {
        symbol: "mJy",
        dimension: Dimension::SpectralFluxDensity,
        description: "millijansky (1e-29 W/m^2/Hz)",
    },
    UnitDef {
        symbol: "kJy",
        dimension: Dimension::SpectralFluxDensity,
        description: "kilojansky (1e-23 W/m^2/Hz)",
    },
    UnitDef {
        symbol: "mol",
        dimension: Dimension::Amount,
        description: "mole",
    },
];

/// The coherent unit of each base dimension: scale exactly one, so every other scale is relative to these.
/// Angles are coherent in arcseconds, where quarter turns are exact.
pub const BASE_UNITS: &[&str] = &["m", "s", "kg", "A", "K", "mol", "arcsec", "mag"];

pub fn lookup_unit(symbol: &str) -> Option<&'static UnitDef> {
    KNOWN_UNITS.iter().find(|u| u.symbol == symbol)
}

pub fn is_known_unit(symbol: &str) -> bool {
    lookup_unit(symbol).is_some()
}

/// Fold a manifest's product or quotient of unit symbols with integer powers.
pub fn fold_unit_text<T>(
    text: &str,
    mut value: T,
    mut combine: impl FnMut(T, &str, i32) -> Option<T>,
) -> Option<T> {
    let text = text.trim();
    if text.is_empty() || text == "1" {
        return Some(value);
    }
    let mut rest = text;
    let mut dividing = false;
    loop {
        let end = rest.find(['*', '/']).unwrap_or(rest.len());
        let factor = &rest[..end];
        let (symbol, exponent) = match factor.split_once('^') {
            Some((symbol, e)) => (
                symbol.trim(),
                e.trim()
                    .parse::<i32>()
                    .ok()
                    .filter(|e| e.unsigned_abs() <= 4096)?,
            ),
            None => (factor.trim(), 1),
        };
        if symbol != "1" {
            value = combine(value, symbol, if dividing { -exponent } else { exponent })?;
        }
        if end == rest.len() {
            break;
        }
        dividing = rest.as_bytes()[end] == b'/';
        rest = &rest[end + 1..];
    }
    Some(value)
}

pub fn normalize_unit_factors(factors: &[(String, i8)]) -> BTreeMap<String, i64> {
    let mut acc: BTreeMap<String, i64> = BTreeMap::new();
    for (sym, exp) in factors {
        if sym == "1" || *exp == 0 {
            continue;
        }
        let next = acc.get(sym).copied().unwrap_or(0) + i64::from(*exp);
        if next == 0 {
            acc.remove(sym);
        } else {
            acc.insert(sym.clone(), next);
        }
    }
    acc
}
