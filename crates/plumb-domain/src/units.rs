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
    pub name: &'static str,
}

// Explicit closed symbol table (no automatic SI-prefix parsing so `m`, `mag`, `Mpc`, `MHz` never collide).
pub const KNOWN_UNITS: &[UnitDef] = &[
    UnitDef {
        symbol: "1",
        dimension: Dimension::Dimensionless,
        name: "dimensionless unity",
    },
    UnitDef {
        symbol: "m",
        dimension: Dimension::Length,
        name: "metre",
    },
    UnitDef {
        symbol: "km",
        dimension: Dimension::Length,
        name: "kilometre",
    },
    UnitDef {
        symbol: "um",
        dimension: Dimension::Length,
        name: "micrometre",
    },
    UnitDef {
        symbol: "nm",
        dimension: Dimension::Length,
        name: "nanometre",
    },
    UnitDef {
        symbol: "cm",
        dimension: Dimension::Length,
        name: "centimetre",
    },
    UnitDef {
        symbol: "mm",
        dimension: Dimension::Length,
        name: "millimetre",
    },
    UnitDef {
        symbol: "fm",
        dimension: Dimension::Length,
        name: "femtometre",
    },
    UnitDef {
        symbol: "AU",
        dimension: Dimension::Length,
        name: "astronomical unit",
    },
    UnitDef {
        symbol: "pc",
        dimension: Dimension::Length,
        name: "parsec",
    },
    UnitDef {
        symbol: "kpc",
        dimension: Dimension::Length,
        name: "kiloparsec",
    },
    UnitDef {
        symbol: "Mpc",
        dimension: Dimension::Length,
        name: "megaparsec",
    },
    UnitDef {
        symbol: "s",
        dimension: Dimension::Time,
        name: "second",
    },
    UnitDef {
        symbol: "ms",
        dimension: Dimension::Time,
        name: "millisecond",
    },
    UnitDef {
        symbol: "us",
        dimension: Dimension::Time,
        name: "microsecond",
    },
    UnitDef {
        symbol: "ns",
        dimension: Dimension::Time,
        name: "nanosecond",
    },
    UnitDef {
        symbol: "d",
        dimension: Dimension::Time,
        name: "day",
    },
    UnitDef {
        symbol: "yr",
        dimension: Dimension::Time,
        name: "Julian year",
    },
    UnitDef {
        symbol: "Gyr",
        dimension: Dimension::Time,
        name: "gigayear",
    },
    UnitDef {
        symbol: "Hz",
        dimension: Dimension::Frequency,
        name: "hertz",
    },
    UnitDef {
        symbol: "kHz",
        dimension: Dimension::Frequency,
        name: "kilohertz",
    },
    UnitDef {
        symbol: "MHz",
        dimension: Dimension::Frequency,
        name: "megahertz",
    },
    UnitDef {
        symbol: "GHz",
        dimension: Dimension::Frequency,
        name: "gigahertz",
    },
    UnitDef {
        symbol: "kg",
        dimension: Dimension::Mass,
        name: "kilogram",
    },
    UnitDef {
        symbol: "g",
        dimension: Dimension::Mass,
        name: "gram",
    },
    UnitDef {
        symbol: "Msun",
        dimension: Dimension::Mass,
        name: "nominal solar mass",
    },
    UnitDef {
        symbol: "J",
        dimension: Dimension::Energy,
        name: "joule",
    },
    UnitDef {
        symbol: "erg",
        dimension: Dimension::Energy,
        name: "erg",
    },
    UnitDef {
        symbol: "eV",
        dimension: Dimension::Energy,
        name: "electronvolt",
    },
    UnitDef {
        symbol: "meV",
        dimension: Dimension::Energy,
        name: "millielectronvolt",
    },
    UnitDef {
        symbol: "keV",
        dimension: Dimension::Energy,
        name: "kiloelectronvolt",
    },
    UnitDef {
        symbol: "MeV",
        dimension: Dimension::Energy,
        name: "megaelectronvolt",
    },
    UnitDef {
        symbol: "GeV",
        dimension: Dimension::Energy,
        name: "gigaelectronvolt",
    },
    UnitDef {
        symbol: "TeV",
        dimension: Dimension::Energy,
        name: "teraelectronvolt",
    },
    UnitDef {
        symbol: "mag",
        dimension: Dimension::Magnitude,
        name: "astronomical magnitude",
    },
    UnitDef {
        symbol: "K",
        dimension: Dimension::Temperature,
        name: "kelvin",
    },
    UnitDef {
        symbol: "mK",
        dimension: Dimension::Temperature,
        name: "millikelvin",
    },
    UnitDef {
        symbol: "uK",
        dimension: Dimension::Temperature,
        name: "microkelvin",
    },
    UnitDef {
        symbol: "arcsec",
        dimension: Dimension::Angle,
        name: "arcsecond",
    },
    UnitDef {
        symbol: "mas",
        dimension: Dimension::Angle,
        name: "milliarcsecond",
    },
    UnitDef {
        symbol: "uas",
        dimension: Dimension::Angle,
        name: "microarcsecond",
    },
    UnitDef {
        symbol: "deg",
        dimension: Dimension::Angle,
        name: "degree",
    },
    UnitDef {
        symbol: "rad",
        dimension: Dimension::Angle,
        name: "radian",
    },
    UnitDef {
        symbol: "N",
        dimension: Dimension::Force,
        name: "newton",
    },
    UnitDef {
        symbol: "W",
        dimension: Dimension::Power,
        name: "watt",
    },
    UnitDef {
        symbol: "Pa",
        dimension: Dimension::Pressure,
        name: "pascal",
    },
    UnitDef {
        symbol: "A",
        dimension: Dimension::Current,
        name: "ampere",
    },
    UnitDef {
        symbol: "C",
        dimension: Dimension::Charge,
        name: "coulomb",
    },
    UnitDef {
        symbol: "V",
        dimension: Dimension::ElectricPotential,
        name: "volt",
    },
    UnitDef {
        symbol: "Ohm",
        dimension: Dimension::Resistance,
        name: "ohm",
    },
    UnitDef {
        symbol: "T",
        dimension: Dimension::MagneticFluxDensity,
        name: "tesla",
    },
    UnitDef {
        symbol: "gauss",
        dimension: Dimension::MagneticFluxDensity,
        name: "gauss",
    },
    UnitDef {
        symbol: "barn",
        dimension: Dimension::Area,
        name: "barn",
    },
    UnitDef {
        symbol: "mbarn",
        dimension: Dimension::Area,
        name: "millibarn",
    },
    UnitDef {
        symbol: "ubarn",
        dimension: Dimension::Area,
        name: "microbarn",
    },
    UnitDef {
        symbol: "nbarn",
        dimension: Dimension::Area,
        name: "nanobarn",
    },
    UnitDef {
        symbol: "pbarn",
        dimension: Dimension::Area,
        name: "picobarn",
    },
    UnitDef {
        symbol: "fbarn",
        dimension: Dimension::Area,
        name: "femtobarn",
    },
    UnitDef {
        symbol: "Jy",
        dimension: Dimension::SpectralFluxDensity,
        name: "jansky",
    },
    UnitDef {
        symbol: "mJy",
        dimension: Dimension::SpectralFluxDensity,
        name: "millijansky",
    },
    UnitDef {
        symbol: "kJy",
        dimension: Dimension::SpectralFluxDensity,
        name: "kilojansky",
    },
    UnitDef {
        symbol: "mol",
        dimension: Dimension::Amount,
        name: "mole",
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
