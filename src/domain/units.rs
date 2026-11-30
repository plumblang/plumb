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
];

pub fn lookup_unit(symbol: &str) -> Option<&'static UnitDef> {
    KNOWN_UNITS.iter().find(|u| u.symbol == symbol)
}

pub fn is_known_unit(symbol: &str) -> bool {
    lookup_unit(symbol).is_some()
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
