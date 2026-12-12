use serde::Deserialize;
use serde::de::{self, DeserializeSeed, MapAccess, SeqAccess, Visitor};
use std::collections::BTreeSet;
use std::fmt;
use thiserror::Error;

#[derive(Debug, Error)]
pub enum StrictJsonError {
    #[error("duplicate JSON key `{key}` in {path}")]
    DuplicateKey { path: String, key: String },
    #[error("invalid JSON in {path}: {source}")]
    Syntax {
        path: String,
        #[source]
        source: serde_json::Error,
    },
}

struct DuplicateKeyChecker;

impl<'de> DeserializeSeed<'de> for DuplicateKeyChecker {
    type Value = ();

    fn deserialize<D>(self, deserializer: D) -> Result<Self::Value, D::Error>
    where
        D: de::Deserializer<'de>,
    {
        deserializer.deserialize_any(DuplicateKeyVisitor)
    }
}

struct DuplicateKeyVisitor;

impl<'de> Visitor<'de> for DuplicateKeyVisitor {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("any valid JSON value without duplicate object keys")
    }

    fn visit_bool<E>(self, _: bool) -> Result<(), E> {
        Ok(())
    }
    fn visit_i64<E>(self, _: i64) -> Result<(), E> {
        Ok(())
    }
    fn visit_u64<E>(self, _: u64) -> Result<(), E> {
        Ok(())
    }
    fn visit_f64<E>(self, _: f64) -> Result<(), E> {
        Ok(())
    }
    fn visit_str<E>(self, _: &str) -> Result<(), E> {
        Ok(())
    }
    fn visit_unit<E>(self) -> Result<(), E> {
        Ok(())
    }
    fn visit_none<E>(self) -> Result<(), E> {
        Ok(())
    }
    fn visit_some<D>(self, deserializer: D) -> Result<(), D::Error>
    where
        D: de::Deserializer<'de>,
    {
        DuplicateKeyChecker.deserialize(deserializer)
    }

    fn visit_seq<A>(self, mut seq: A) -> Result<(), A::Error>
    where
        A: SeqAccess<'de>,
    {
        while seq.next_element_seed(DuplicateKeyChecker)?.is_some() {}
        Ok(())
    }

    fn visit_map<A>(self, mut map: A) -> Result<(), A::Error>
    where
        A: MapAccess<'de>,
    {
        let mut seen = BTreeSet::new();
        while let Some(key) = map.next_key::<String>()? {
            if !seen.insert(key.clone()) {
                return Err(de::Error::custom(format!("DUPLICATE_KEY:{key}")));
            }
            map.next_value_seed(DuplicateKeyChecker)?;
        }
        Ok(())
    }
}

pub fn parse_json_strict<T: for<'de> Deserialize<'de>>(
    bytes: &[u8],
    path_label: &str,
) -> Result<T, StrictJsonError> {
    let mut de = serde_json::Deserializer::from_slice(bytes);
    if let Err(err) = DuplicateKeyChecker.deserialize(&mut de) {
        let msg = err.to_string();
        if let Some(rest) = msg.strip_prefix("DUPLICATE_KEY:") {
            let key = rest
                .rsplit_once(" at line ")
                .map_or(rest, |(key, _)| key)
                .to_string();
            return Err(StrictJsonError::DuplicateKey {
                path: path_label.to_string(),
                key,
            });
        }
        return Err(StrictJsonError::Syntax {
            path: path_label.to_string(),
            source: err,
        });
    }
    serde_json::from_slice(bytes).map_err(|source| StrictJsonError::Syntax {
        path: path_label.to_string(),
        source,
    })
}

/// Serde accepts positional arrays for structs. Keep its field decoder private
/// so even a direct `Type::deserialize` must enter a map and pass the record check.
/// Forwarding MapAccess preserves exact numeric tokens for raw data fields.
#[doc(hidden)]
#[macro_export]
macro_rules! json_object {
    ($(#[$attr:meta])* pub $kind:ident $record:ident $fields:tt $(=> $check:path)?) => {
        #[derive(Debug, Clone, PartialEq, Eq, serde::Serialize)]
        $(#[$attr])*
        pub $kind $record $fields

        impl<'de> serde::Deserialize<'de> for $record {
            fn deserialize<D: serde::Deserializer<'de>>(de: D) -> Result<Self, D::Error> {
                struct Object;

                impl<'de> serde::de::Visitor<'de> for Object {
                    type Value = $record;

                    fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                        f.write_str(concat!("a JSON object for ", stringify!($record)))
                    }

                    fn visit_map<A: serde::de::MapAccess<'de>>(self, map: A) -> Result<$record, A::Error> {
                        type Record = $record;
                        #[derive(serde::Deserialize)]
                        #[serde(remote = "Record", deny_unknown_fields)]
                        $(#[$attr])*
                        $kind Fields $fields

                        let record = Fields::deserialize(serde::de::value::MapAccessDeserializer::new(map))?;
                        $($check(&record).map_err(serde::de::Error::custom)?;)?
                        Ok(record)
                    }
                }

                de.deserialize_map(Object)
            }
        }
    };
}

/// Keep decimal digits directly from JSON, without a binary floating-point conversion.
#[derive(Deserialize)]
#[serde(transparent)]
pub struct ExactText(#[serde(deserialize_with = "exact_text")] pub String);

pub fn exact_text<'de, D>(deserializer: D) -> Result<String, D::Error>
where
    D: de::Deserializer<'de>,
{
    let raw = Box::<serde_json::value::RawValue>::deserialize(deserializer)?;
    let text = raw.get();
    match text.as_bytes().first() {
        Some(b'"') => serde_json::from_str(text).map_err(de::Error::custom),
        Some(b'-' | b'0'..=b'9') => Ok(text.to_owned()),
        _ => Err(de::Error::custom(
            "expected a JSON number or quoted exact value",
        )),
    }
}
