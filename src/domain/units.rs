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
        symbol: "l_Pl",
        dimension: Dimension::Length,
        description: "Planck length",
    },
    UnitDef {
        symbol: "s",
        dimension: Dimension::Time,
        description: "second",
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
        symbol: "eV",
        dimension: Dimension::Energy,
        description: "electronvolt",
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
        symbol: "mol",
        dimension: Dimension::Amount,
        description: "mole",
    },
];

pub fn lookup_unit(symbol: &str) -> Option<&'static UnitDef> {
    KNOWN_UNITS.iter().find(|u| u.symbol == symbol)
}

pub fn is_known_unit(symbol: &str) -> bool {
    lookup_unit(symbol).is_some()
}

/// Fold a manifest's product or quotient of unit symbols with integer powers.
pub(crate) fn fold_unit_text<T>(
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

pub fn normalize_unit_factors(factors: &[(String, i8)]) -> BTreeMap<String, i8> {
    let mut acc: BTreeMap<String, i8> = BTreeMap::new();
    for (sym, exp) in factors {
        if sym == "1" || *exp == 0 {
            continue;
        }
        let next = acc.get(sym).copied().unwrap_or(0).saturating_add(*exp);
        if next == 0 {
            acc.remove(sym);
        } else {
            acc.insert(sym.clone(), next);
        }
    }
    acc
}
