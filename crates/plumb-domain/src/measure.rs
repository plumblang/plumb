use num_rational::BigRational;
use serde::de::{self, MapAccess, Visitor, value::MapAccessDeserializer};
use serde::{Deserialize, Deserializer, Serialize};
use std::collections::BTreeMap;
use std::fmt;

pub type Measures = BTreeMap<String, Measure>;

/// One textual annotation, exact scalar, or two-sided enclosure.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(untagged)]
pub enum Measure {
    Text(String),
    Interval(IntervalBound),
}

impl Measure {
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Self::Text(s) => Some(s),
            Self::Interval(_) => None,
        }
    }

    pub fn as_interval(&self) -> Option<&IntervalBound> {
        match self {
            Self::Interval(bound) => Some(bound),
            Self::Text(_) => None,
        }
    }

    pub fn as_rational(&self) -> Option<BigRational> {
        canonical_rational(self.as_str()?)
    }
}

impl From<String> for Measure {
    fn from(value: String) -> Self {
        Self::Text(value)
    }
}

impl From<&str> for Measure {
    fn from(value: &str) -> Self {
        Self::Text(value.to_owned())
    }
}

impl From<IntervalBound> for Measure {
    fn from(value: IntervalBound) -> Self {
        Self::Interval(value)
    }
}

impl PartialEq<str> for Measure {
    fn eq(&self, other: &str) -> bool {
        self.as_str() == Some(other)
    }
}

impl PartialEq<&str> for Measure {
    fn eq(&self, other: &&str) -> bool {
        self == *other
    }
}

impl PartialEq<String> for Measure {
    fn eq(&self, other: &String) -> bool {
        self == other.as_str()
    }
}

impl fmt::Display for Measure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Text(s) => f.write_str(s),
            Self::Interval(bound) => bound.fmt(f),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Serialize)]
pub struct IntervalBound {
    pub lo: String,
    pub hi: String,
}

impl IntervalBound {
    pub fn exact(lo: &BigRational, hi: &BigRational) -> Self {
        Self {
            lo: lo.to_string(),
            hi: hi.to_string(),
        }
    }

    pub fn rationals(&self) -> Option<(BigRational, BigRational)> {
        let lo = canonical_rational(&self.lo)?;
        let hi = canonical_rational(&self.hi)?;
        (lo <= hi).then_some((lo, hi))
    }
}

impl fmt::Display for IntervalBound {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "[{}, {}]", self.lo, self.hi)
    }
}

pub fn canonical_rational(text: &str) -> Option<BigRational> {
    text.parse::<BigRational>()
        .ok()
        .filter(|q| q.to_string() == text)
}

pub(crate) fn endpoint_pair<'de, D: Deserializer<'de>>(
    deserializer: D,
) -> Result<(String, String), D::Error> {
    struct Object;

    impl<'de> Visitor<'de> for Object {
        type Value = (String, String);

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("an object with lo and hi endpoints")
        }

        fn visit_map<A: MapAccess<'de>>(self, map: A) -> Result<Self::Value, A::Error> {
            #[derive(Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Endpoints {
                lo: String,
                hi: String,
            }

            let Endpoints { lo, hi } = Endpoints::deserialize(MapAccessDeserializer::new(map))?;
            Ok((lo, hi))
        }
    }

    // A derived struct deserializer would also accept a positional array.
    deserializer.deserialize_map(Object)
}

impl<'de> Deserialize<'de> for IntervalBound {
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let (lo, hi) = endpoint_pair(deserializer)?;
        let interval = IntervalBound { lo, hi };
        if interval.rationals().is_none() {
            return Err(de::Error::custom(
                "expected canonical rational endpoints with lo <= hi",
            ));
        }
        Ok(interval)
    }
}

pub(crate) fn check_comparison_value(metric: &str, value: &Measure) -> Result<(), String> {
    let valid = match metric {
        "published_contour_membership" => value == "entire admitted box",
        "chi2.hi" => value.as_rational().is_some(),
        "q_dmap" => value.as_interval().is_some(),
        "chi2" | "chi2_min" | "predicted" | "interval_membership" | "excess" | "p_value" => {
            value.as_interval().is_some() || value.as_rational().is_some()
        }
        _ => return Err(format!("unknown comparison metric `{metric}`")),
    };
    valid
        .then_some(())
        .ok_or_else(|| format!("invalid comparison value for metric `{metric}`"))
}

pub fn optional_interval<'de, D: Deserializer<'de>>(
    d: D,
) -> Result<Option<IntervalBound>, D::Error> {
    IntervalBound::deserialize(d).map(Some)
}

fn quantity_name(key: &str) -> bool {
    matches!(
        key,
        "chi2"
            | "value"
            | "predicted"
            | "residual"
            | "bound"
            | "limit"
            | "excess"
            | "confidence"
            | "p_value"
            | "relative_prediction"
    )
}

// Measure names determine the numerical contract. Annotations can contain arbitrary
// text, including brackets, units, and quoted source expressions.
fn valid_measure(key: &str, value: &Measure) -> bool {
    let interval = matches!(value, Measure::Interval(_));
    let scalar = || value.as_rational().is_some();
    match key {
        "contour.unit" => !interval,
        "chi2_min" | "interval" | "q_dmap" | "chi2.cutoff" => interval,
        "nullspace.contrast" | "counterexample.family_case" => interval || scalar(),
        _ if quantity_name(key) => interval || scalar(),
        "chi2.hi"
        | "chi2_min.lo"
        | "core.chi2_min.lo"
        | "conditional.chi2.lo"
        | "chi2_profiled.lo"
        | "chi2_no_sys.lo"
        | "chi2_with_sys.hi"
        | "interval.level" => scalar(),
        "chi2.lo" | "chi2_min.hi" | "interval.lower" | "interval.upper" => false,
        _ if key.ends_with(".chi2.cutoff") => interval,
        _ if key.ends_with(".chi2.hi") => scalar(),
        _ if matches!(key.rsplit_once('.'), Some((base, "lo" | "hi"))
            if matches!(base, "q_dmap" | "chi2.cutoff")
                || base.ends_with(".chi2.cutoff") || quantity_name(base)) =>
        {
            false
        }
        _ => match key.split_once('.') {
            Some(("at" | "param" | "witness" | "coordinate", name)) if name.ends_with(".unit") => {
                !interval
            }
            Some(("at", name)) if name.ends_with(".fixed") => interval || scalar(),
            Some(("at" | "param" | "qhat" | "surrogate_qhat" | "counterexample", _)) => interval,
            Some(("witness" | "coordinate", _)) => interval || scalar(),
            Some(("upstream", name)) if name.ends_with(".chi2_min") => interval || scalar(),
            _ => true,
        },
    }
}

pub(crate) fn read_measures<'de, D: Deserializer<'de>>(d: D) -> Result<Measures, D::Error> {
    struct Map;

    impl<'de> Visitor<'de> for Map {
        type Value = Measures;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("a map of named measures")
        }

        fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Measures, A::Error> {
            let mut measures = Measures::new();
            while let Some((key, value)) = map.next_entry::<String, Measure>()? {
                if !valid_measure(&key, &value) {
                    return Err(de::Error::custom(format!(
                        "invalid numerical measure `{key}`"
                    )));
                }
                if measures.insert(key, value).is_some() {
                    return Err(de::Error::custom("duplicate measure name"));
                }
            }
            Ok(measures)
        }
    }

    d.deserialize_map(Map)
}
