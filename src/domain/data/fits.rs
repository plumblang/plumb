use super::{DataError, DenseArtifact, TableData, csv::row_identity, reject_lfs_pointer};
use num_rational::BigRational;
use std::collections::{BTreeMap, BTreeSet};

const BLOCK: usize = 2880;
const MAX_ELEMENTS: usize = 1 << 31;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum HduSelection {
    Index(usize),
    Name(String),
}

#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Config {
    pub hdu: Option<HduSelection>,
    pub labels: Vec<String>,
    pub objects: Option<String>,
}

#[derive(Debug)]
pub enum Data {
    Dense(DenseArtifact),
    Table(TableData, BTreeSet<String>),
}

fn err(s: &str) -> DataError {
    DataError(s.to_owned())
}

pub fn decode(bytes: &[u8]) -> Result<DenseArtifact, DataError> {
    match decode_with(bytes, &Config::default())?.0 {
        Data::Dense(data) => Ok(data),
        Data::Table(..) => Err(err("expected a FITS image")),
    }
}

pub fn decode_with(bytes: &[u8], cfg: &Config) -> Result<(Data, usize), DataError> {
    reject_lfs_pointer(bytes)?;
    let mut rest = bytes;
    let primary = Hdu::read(&mut rest, true)?;
    let has_primary_image = primary.header.get("NAXIS")? != "0";
    if primary
        .header
        .optional("EXTEND")
        .is_some_and(|v| !matches!(v, "T" | "F"))
        || (!rest.is_empty() && primary.header.optional("EXTEND") != Some("T"))
    {
        return Err(err(
            "FITS extensions require EXTEND = T in the primary header",
        ));
    }
    let mut hdus = vec![primary];
    let mut names = BTreeMap::new();
    while !rest.is_empty() {
        let hdu = Hdu::read(&mut rest, false)?;
        if let Some(name) = hdu.header.string("EXTNAME")?
            && names.insert(name.clone(), hdus.len()).is_some()
        {
            return Err(DataError(format!("duplicate FITS EXTNAME {name:?}")));
        }
        hdus.push(hdu);
    }
    let index = match &cfg.hdu {
        Some(HduSelection::Index(n)) => n
            .checked_sub(1)
            .filter(|&i| i < hdus.len())
            .ok_or_else(|| DataError(format!("missing FITS HDU index {n}")))?,
        Some(HduSelection::Name(name)) => *names
            .get(name)
            .ok_or_else(|| DataError(format!("missing FITS HDU EXTNAME {name:?}")))?,
        None if has_primary_image => 0,
        None if hdus.len() == 2 => 1,
        None if hdus.len() == 1 => return Err(err("empty FITS primary HDU has no extension")),
        None => return Err(err("ambiguous FITS extensions; specify an hdu pin")),
    };
    let hdu = &hdus[index];
    let data = if index == 0 {
        require_image_pins(cfg)?;
        Data::Dense(decode_primary(hdu)?)
    } else {
        if hdu.header.string("XTENSION")?.as_deref() != Some("BINTABLE") {
            return Err(err("unsupported FITS extension; expected BINTABLE"));
        }
        match hdu.header.optional("ZIMAGE") {
            Some("T") => {
                require_image_pins(cfg)?;
                Data::Dense(super::fits_tiles::decode(hdu)?)
            }
            None | Some("F") => decode_table(hdu, cfg)?,
            _ => return Err(err("invalid FITS ZIMAGE value")),
        }
    };
    Ok((data, index + 1))
}

fn require_image_pins(cfg: &Config) -> Result<(), DataError> {
    if !cfg.labels.is_empty() || cfg.objects.is_some() {
        return Err(err("labels and objects require a FITS BINTABLE table"));
    }
    Ok(())
}

pub(super) struct Header<'a>(BTreeMap<&'a str, &'a str>);

impl<'a> Header<'a> {
    fn read(bytes: &mut &'a [u8], first: &str) -> Result<Self, DataError> {
        let mut fields = BTreeMap::new();
        let mut first_card = true;
        loop {
            let (block, rest) = bytes
                .split_first_chunk::<BLOCK>()
                .ok_or_else(|| {
                    err("truncated FITS header. Supply a complete header with an END card and padding to a 2880-byte block")
                })?;
            *bytes = rest;
            for (i, raw) in block.as_chunks::<80>().0.iter().enumerate() {
                if !raw.iter().all(|b| (0x20..=0x7e).contains(b)) {
                    return Err(err("non-ASCII FITS header card"));
                }
                let card = std::str::from_utf8(raw).unwrap();
                let key = card[..8].trim_end();
                if first_card && key != first {
                    return Err(DataError(format!("expected first FITS HDU card {first}")));
                }
                first_card = false;
                if key == "END" {
                    if card[8..].trim_end() != ""
                        || block[80 * (i + 1)..].iter().any(|b| *b != b' ')
                    {
                        return Err(err("invalid END card or FITS header padding"));
                    }
                    return Ok(Self(fields));
                }
                if !is_structural(key) {
                    continue;
                }
                if let Some(value) = card[8..].strip_prefix("= ") {
                    if fields.insert(key, value.trim_start()).is_some() {
                        return Err(DataError(format!("duplicate FITS keyword {key}")));
                    }
                } else {
                    return Err(DataError(format!("invalid FITS assignment for {key}")));
                }
            }
        }
    }

    pub(super) fn optional(&self, key: &str) -> Option<&'a str> {
        self.0.get(key).map(|s| s.split('/').next().unwrap().trim())
    }

    pub(super) fn get(&self, key: &str) -> Result<&'a str, DataError> {
        self.optional(key)
            .ok_or_else(|| DataError(format!("missing FITS keyword {key}")))
    }

    pub(super) fn number(&self, key: &str) -> Result<usize, DataError> {
        self.get(key)?.parse().map_err(|_| {
            DataError(format!(
                "invalid FITS integer {key}. Supply a nonnegative integer"
            ))
        })
    }

    pub(super) fn positive(&self, key: &str) -> Result<usize, DataError> {
        let n = self.number(key)?;
        if n == 0 {
            return Err(DataError(format!("FITS {key} must be positive")));
        }
        Ok(n)
    }

    pub(super) fn string(&self, key: &str) -> Result<Option<String>, DataError> {
        let Some(raw) = self.0.get(key) else {
            return Ok(None);
        };
        let malformed = || DataError(format!("invalid FITS string {key}"));
        let mut tail = raw.strip_prefix('\'').ok_or_else(malformed)?;
        let mut out = String::new();
        loop {
            let (part, rest) = tail.split_once('\'').ok_or_else(malformed)?;
            out.push_str(part);
            if let Some(next) = rest.strip_prefix('\'') {
                out.push('\'');
                tail = next;
            } else if rest.trim_start().is_empty() || rest.trim_start().starts_with('/') {
                return Ok(Some(out.trim_end_matches(' ').to_owned()));
            } else {
                return Err(malformed());
            }
        }
    }

    pub(super) fn has(&self, key: &str) -> bool {
        self.0.contains_key(key)
    }

    pub(super) fn identity(&self, key: &str, expected: i32) -> Result<(), DataError> {
        if let Some(value) = self.optional(key)
            && !exact_integer(value, expected)
        {
            return Err(DataError(format!("unsupported FITS {key} = {value}")));
        }
        Ok(())
    }

    pub(super) fn check_indices(&self, prefix: &str, count: usize) -> Result<(), DataError> {
        for key in self.0.keys() {
            if let Some(suffix) = indexed_key(key, prefix)
                && (suffix.starts_with('0') || suffix.parse::<usize>().map_or(true, |n| n > count))
            {
                return Err(DataError(format!("extra FITS index in {key}")));
            }
        }
        Ok(())
    }
}

fn indexed_key<'a>(key: &'a str, prefix: &str) -> Option<&'a str> {
    key.strip_prefix(prefix)
        .filter(|s| !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
}

fn is_structural(key: &str) -> bool {
    matches!(
        key,
        "SIMPLE"
            | "XTENSION"
            | "EXTEND"
            | "BITPIX"
            | "NAXIS"
            | "BSCALE"
            | "BZERO"
            | "BLANK"
            | "GROUPS"
            | "GCOUNT"
            | "PCOUNT"
            | "EXTNAME"
            | "THEAP"
            | "TFIELDS"
            | "ZIMAGE"
            | "ZCMPTYPE"
            | "ZBITPIX"
            | "ZNAXIS"
            | "ZSCALE"
            | "ZZERO"
            | "ZQUANTIZ"
            | "ZBLANK"
            | "ZMASKCMP"
            | "ZDITHER0"
            | "ZTABLE"
    ) || [
        "NAXIS", "TTYPE", "TFORM", "TSCAL", "TZERO", "TNULL", "ZNAXIS", "ZTILE", "ZNAME", "ZVAL",
    ]
    .iter()
    .any(|prefix| indexed_key(key, prefix).is_some())
}

pub(super) struct Hdu<'a> {
    pub header: Header<'a>,
    pub data: &'a [u8],
}

impl<'a> Hdu<'a> {
    fn read(bytes: &mut &'a [u8], primary: bool) -> Result<Self, DataError> {
        let header = Header::read(bytes, if primary { "SIMPLE" } else { "XTENSION" })?;
        if primary
            && (header.get("SIMPLE")? != "T"
                || header.has("XTENSION")
                || header.optional("GROUPS") == Some("T"))
        {
            return Err(err("unsupported FITS primary header"));
        }
        let width = match header.get("BITPIX")? {
            "8" => 1,
            "16" => 2,
            "-32" | "32" => 4,
            "-64" | "64" => 8,
            _ => return Err(err("unsupported FITS BITPIX")),
        };
        let dimensions = header.number("NAXIS")?;
        if dimensions > 999 {
            return Err(err("invalid FITS NAXIS"));
        }
        header.check_indices("NAXIS", dimensions)?;
        let mut elements = usize::from(dimensions != 0);
        for i in 1..=dimensions {
            elements = elements
                .checked_mul(header.number(&format!("NAXIS{i}"))?)
                .ok_or_else(|| err("FITS element count overflow"))?;
        }
        if primary && dimensions == 0 {
            if header.has("BLANK") {
                return Err(err("unsupported FITS primary BLANK"));
            }
            header.identity("BSCALE", 1)?;
            header.identity("BZERO", 0)?;
        }
        let (parameters, groups) = if primary {
            (0, 1)
        } else {
            header.string("XTENSION")?;
            (header.number("PCOUNT")?, header.positive("GCOUNT")?)
        };
        let size = elements
            .checked_add(parameters)
            .and_then(|n| n.checked_mul(groups))
            .and_then(|n| n.checked_mul(width))
            .ok_or_else(|| err("FITS data size overflow"))?;
        let padded = size
            .div_ceil(BLOCK)
            .checked_mul(BLOCK)
            .ok_or_else(|| err("FITS padded size overflow"))?;
        let (payload, rest) = bytes
            .split_at_checked(padded)
            .ok_or_else(|| err("incorrect FITS file length or truncated HDU"))?;
        let (data, padding) = payload.split_at(size);
        if padding.iter().any(|&n| n != 0) {
            return Err(err("invalid FITS data padding"));
        }
        *bytes = rest;
        Ok(Self { header, data })
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Numeric {
    F32,
    F64,
    I16,
    I32,
    I64,
    U8,
}

impl Numeric {
    pub(super) fn width(self) -> usize {
        match self {
            Self::U8 => 1,
            Self::I16 => 2,
            Self::F32 | Self::I32 => 4,
            Self::F64 | Self::I64 => 8,
        }
    }

    pub(super) fn value(self, bytes: &[u8]) -> f64 {
        match self {
            Self::U8 => f64::from(bytes[0]),
            Self::I16 => f64::from(i16::from_be_bytes(bytes.try_into().unwrap())),
            Self::I32 => f64::from(i32::from_be_bytes(bytes.try_into().unwrap())),
            Self::I64 => i64::from_be_bytes(bytes.try_into().unwrap()) as f64,
            Self::F32 => f64::from(f32::from_be_bytes(bytes.try_into().unwrap())),
            Self::F64 => f64::from_be_bytes(bytes.try_into().unwrap()),
        }
    }

    fn text(self, bytes: &[u8]) -> Result<String, DataError> {
        match self {
            Self::U8 | Self::I16 | Self::I32 => Ok(self.value(bytes).to_string()),
            Self::I64 => Ok(i64::from_be_bytes(bytes.try_into().unwrap()).to_string()),
            Self::F32 | Self::F64 => BigRational::from_float(self.value(bytes))
                .map(|value| value.to_string())
                .ok_or_else(|| err("non-finite value in FITS table")),
        }
    }
}

fn primary_image(hdu: &Hdu<'_>) -> Result<(Numeric, Vec<usize>), DataError> {
    let h = &hdu.header;
    if h.has("BLANK") {
        return Err(err("unsupported FITS primary BLANK"));
    }
    h.identity("BSCALE", 1)?;
    h.identity("BZERO", 0)?;
    let bitpix = h.get("BITPIX")?;
    let numeric = match bitpix {
        "-32" => Numeric::F32,
        "-64" => Numeric::F64,
        _ => {
            return Err(DataError(format!(
                "unsupported primary FITS BITPIX = {bitpix}. Export the primary image with BITPIX = -32 or -64"
            )));
        }
    };
    let naxis = h.get("NAXIS")?;
    let dims = match naxis {
        "1" => 1,
        "2" => 2,
        _ => {
            return Err(DataError(format!(
                "unsupported primary FITS NAXIS = {naxis}. Export a one- or two-dimensional primary image"
            )));
        }
    };
    let mut shape = Vec::with_capacity(dims);
    for i in (1..=dims).rev() {
        shape.push(h.positive(&format!("NAXIS{i}"))?);
    }
    if hdu.data.len() / numeric.width() > MAX_ELEMENTS {
        return Err(err("FITS element count exceeds limit"));
    }
    Ok((numeric, shape))
}

fn decode_primary(hdu: &Hdu<'_>) -> Result<DenseArtifact, DataError> {
    let (numeric, shape) = primary_image(hdu)?;
    let data = hdu
        .data
        .chunks_exact(numeric.width())
        .enumerate()
        .map(|(i, bytes)| {
            let value = numeric.value(bytes);
            if value.is_finite() {
                Ok(value)
            } else {
                let position = match shape.as_slice() {
                    [_, columns] => format!("row {}, column {}", i / columns + 1, i % columns + 1),
                    _ => format!("row {}", i + 1),
                };
                Err(DataError(format!(
                    "non-finite FITS value at flat index {i} ({position}). Supply a finite value"
                )))
            }
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(DenseArtifact {
        shape,
        data: data.into(),
        exact: true,
    })
}

#[derive(Clone, Copy)]
pub(super) enum ColumnType {
    Numeric(Numeric),
    Ascii,
    Descriptor {
        word: usize,
        element: Numeric,
        max: Option<usize>,
    },
}

pub(super) struct Column {
    pub name: String,
    pub start: usize,
    pub end: usize,
    pub ty: ColumnType,
}

pub(super) struct TableLayout {
    pub row_bytes: usize,
    pub row_count: usize,
    pub columns: Vec<Column>,
    pub table_end: usize,
}

impl TableLayout {
    pub(super) fn read(h: &Header<'_>, tiled: bool) -> Result<Self, DataError> {
        if h.get("BITPIX")? != "8" || h.get("NAXIS")? != "2" || h.get("GCOUNT")? != "1" {
            return Err(err("invalid FITS BINTABLE BITPIX, NAXIS or GCOUNT"));
        }
        let row_bytes = h.positive("NAXIS1")?;
        let row_count = h.positive("NAXIS2")?;
        let table_end = row_bytes
            .checked_mul(row_count)
            .ok_or_else(|| err("FITS table size overflow"))?;
        let count = h.positive("TFIELDS")?;
        if count > 999 {
            return Err(err("FITS TFIELDS exceeds 999"));
        }
        for key in ["TTYPE", "TFORM", "TSCAL", "TZERO", "TNULL"] {
            h.check_indices(key, count)?;
        }
        let mut names = BTreeSet::new();
        let mut columns = Vec::with_capacity(count);
        let mut start = 0usize;
        for index in 1..=count {
            let name = h
                .string(&format!("TTYPE{index}"))?
                .map(|name| name.trim().to_owned())
                .filter(|name| !name.is_empty())
                .ok_or_else(|| DataError(format!("missing or empty FITS TTYPE{index}")))?;
            if !names.insert(name.clone()) {
                return Err(DataError(format!("duplicate FITS column name {name:?}")));
            }
            h.identity(&format!("TSCAL{index}"), 1)?;
            h.identity(&format!("TZERO{index}"), 0)?;
            if h.has(&format!("TNULL{index}")) {
                return Err(DataError(format!("unsupported FITS TNULL{index}")));
            }
            let key = format!("TFORM{index}");
            let format = h
                .string(&key)?
                .ok_or_else(|| DataError(format!("missing FITS {key}")))?;
            let (ty, width) = column_type(&format, tiled)?;
            let end = start
                .checked_add(width)
                .ok_or_else(|| err("FITS column width overflow"))?;
            columns.push(Column {
                name,
                start,
                end,
                ty,
            });
            start = end;
        }
        if start != row_bytes {
            return Err(err("FITS column widths do not match NAXIS1"));
        }
        Ok(Self {
            row_bytes,
            row_count,
            columns,
            table_end,
        })
    }
}

fn numeric_type(code: &str) -> Option<Numeric> {
    Some(match code {
        "E" => Numeric::F32,
        "D" => Numeric::F64,
        "I" => Numeric::I16,
        "J" => Numeric::I32,
        "K" => Numeric::I64,
        "B" => Numeric::U8,
        _ => return None,
    })
}

fn column_type(format: &str, tiled: bool) -> Result<(ColumnType, usize), DataError> {
    let unsupported = || DataError(format!("unsupported FITS TFORM {format:?}"));
    let (repeat, code) = format.split_at(
        format
            .find(|c: char| !c.is_ascii_digit())
            .ok_or_else(unsupported)?,
    );
    let repeat = if repeat.is_empty() {
        1
    } else {
        repeat.parse::<usize>().map_err(|_| unsupported())?
    };
    if code == "A" && repeat != 0 && !tiled {
        return Ok((ColumnType::Ascii, repeat));
    }
    if repeat != 1 {
        return Err(unsupported());
    }
    if !tiled {
        let number = numeric_type(code).ok_or_else(unsupported)?;
        return Ok((ColumnType::Numeric(number), number.width()));
    }
    let (word, element) = match code.as_bytes().first() {
        Some(b'P') => (4, &code[1..]),
        Some(b'Q') => (8, &code[1..]),
        _ => return Err(unsupported()),
    };
    let (element, max) = match element.split_once('(') {
        Some((element, max)) => (
            element,
            Some(
                max.strip_suffix(')')
                    .and_then(|n| n.parse().ok())
                    .ok_or_else(unsupported)?,
            ),
        ),
        None => (element, None),
    };
    let element = numeric_type(element).ok_or_else(unsupported)?;
    Ok((ColumnType::Descriptor { word, element, max }, 2 * word))
}

fn decode_table(hdu: &Hdu<'_>, cfg: &Config) -> Result<Data, DataError> {
    let h = &hdu.header;
    if h.number("PCOUNT")? != 0 || h.optional("ZTABLE").is_some_and(|z| z != "F") {
        return Err(err("expected a fixed-width FITS BINTABLE with PCOUNT = 0"));
    }
    let layout = TableLayout::read(h, false)?;
    if h.has("THEAP") && h.number("THEAP")? != layout.table_end {
        return Err(err("invalid FITS THEAP for fixed-width table"));
    }
    let header: Vec<_> = layout.columns.iter().map(|c| c.name.clone()).collect();
    let mut identity = row_identity(&header, &cfg.labels, cfg.objects.as_deref())
        .map_err(|e| DataError(format!("FITS BINTABLE: {e}")))?;
    let mut text_columns = BTreeSet::new();
    for (i, column) in layout.columns.iter().enumerate() {
        if matches!(column.ty, ColumnType::Ascii) {
            if !identity.is_metadata(i) {
                return Err(DataError(format!(
                    "FITS text column `{}` must be pinned via `labels` or `objects`",
                    column.name
                )));
            }
            text_columns.insert(column.name.clone());
        }
    }
    let mut rows = Vec::with_capacity(layout.row_count);
    for (i, row) in hdu.data.chunks_exact(layout.row_bytes).enumerate() {
        let cells = layout
            .columns
            .iter()
            .map(|c| {
                let bytes = &row[c.start..c.end];
                match c.ty {
                    ColumnType::Numeric(number) => number.text(bytes),
                    ColumnType::Ascii if bytes.iter().all(|b| (0x20..=0x7e).contains(b)) => {
                        Ok(std::str::from_utf8(bytes)
                            .unwrap()
                            .trim_end_matches(' ')
                            .to_owned())
                    }
                    ColumnType::Ascii => Err(err("non-printable ASCII in FITS table")),
                    ColumnType::Descriptor { .. } => unreachable!("fixed-width table"),
                }
                .map_err(|e| DataError(format!("FITS row {}, column `{}`: {e}", i + 1, c.name)))
            })
            .collect::<Result<Vec<_>, _>>()?;
        identity.push(&cells, format_args!("FITS row {}", i + 1))?;
        rows.push(cells);
    }
    Ok(Data::Table(identity.finish(header, rows), text_columns))
}
fn exact_integer(s: &str, expected: i32) -> bool {
    // Scaling cards are decimal. A value just above one can itself round to one in binary64.
    let s = s.replace(['D', 'd'], "E");
    let (mantissa, exp) = s.split_once(['e', 'E']).unwrap_or((&s, "0"));
    let Ok(exp) = exp.parse::<i32>() else {
        return false;
    };
    let unsigned = match mantissa.as_bytes().first() {
        Some(b'+') => &mantissa[1..],
        Some(b'-') if expected == 0 => &mantissa[1..],
        _ => mantissa,
    };
    let (whole, frac) = unsigned.split_once('.').unwrap_or((unsigned, ""));
    let digits = format!("{whole}{frac}");
    if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
        return false;
    }
    let digits = digits.trim_start_matches('0');
    if expected == 0 {
        return digits.is_empty();
    }
    digits.trim_end_matches('0') == "1"
        && i64::from(exp) + digits.len() as i64 - 1 == frac.len() as i64
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn malformed_primary_images() {
        let valid = include_bytes!("../../../examples/data/synthetic_flux.fits");
        assert_eq!(&*decode(valid).unwrap().data, &[1., 2., 3., 4.]);
        let mut single = valid.to_vec();
        single[80..160].copy_from_slice(format!("{:<80}", "BITPIX  = -32").as_bytes());
        single[2880..].fill(0);
        for (i, x) in [-0.0f32, 1.5, -2.25, f32::MIN_POSITIVE].iter().enumerate() {
            single[2880 + 4 * i..2884 + 4 * i].copy_from_slice(&x.to_be_bytes());
        }
        let d = decode(&single).unwrap();
        assert_eq!(d.data[0].to_bits(), (-0.0f64).to_bits());
        assert_eq!(&d.data[1..], &[1.5, -2.25, f32::MIN_POSITIVE as f64]);
        for card in [
            "BSCALE  = 2",
            "BSCALE  = 1.0000000000000000001",
            "BITPIX  = 16",
            "XTENSION= 'IMAGE'",
            "END     = 1",
            "BLANK   = 0",
        ] {
            let mut bytes = valid.to_vec();
            bytes[400..480].copy_from_slice(format!("{:<80}", "END").as_bytes());
            bytes[320..400].copy_from_slice(format!("{card:<80}").as_bytes());
            assert!(decode(&bytes).is_err(), "{card}");
        }
        let mut nan = valid.to_vec();
        nan[2888..2896].copy_from_slice(&f64::NAN.to_be_bytes());
        assert!(decode(&nan).unwrap_err().to_string().contains("index 1"));
        assert!(decode(&valid[..3000]).is_err());
        let mut trailing = valid.to_vec();
        trailing.resize(8640, 0);
        assert!(decode(&trailing).is_err());
    }
    fn hdu(cards: &[&str], data: &[u8]) -> Vec<u8> {
        let mut bytes = Vec::new();
        for card in cards.iter().copied().chain(["END"]) {
            assert!(card.len() <= 80);
            bytes.extend(format!("{card:<80}").into_bytes());
        }
        bytes.resize(bytes.len().next_multiple_of(BLOCK), b' ');
        bytes.extend_from_slice(data);
        bytes.resize(bytes.len().next_multiple_of(BLOCK), 0);
        bytes
    }

    fn empty_primary() -> Vec<u8> {
        hdu(
            &["SIMPLE  = T", "BITPIX  = 8", "NAXIS   = 0", "EXTEND  = T"],
            &[],
        )
    }

    fn table_extension(name: &str) -> Vec<u8> {
        let mut row = Vec::new();
        row.extend(0.1f32.to_be_bytes());
        row.extend(0.1f64.to_be_bytes());
        row.extend((-123i16).to_be_bytes());
        row.extend((-456i32).to_be_bytes());
        row.extend(i64::MAX.to_be_bytes());
        row.push(255);
        row.extend(b"id   ");
        row.extend(b"object  ");
        let extname = format!("EXTNAME = '{name}'");
        hdu(
            &[
                "XTENSION= 'BINTABLE'",
                "BITPIX  = 8",
                "NAXIS   = 2",
                "NAXIS1  = 40",
                "NAXIS2  = 1",
                "PCOUNT  = 0",
                "GCOUNT  = 1",
                "TFIELDS = 8",
                &extname,
                "TTYPE1  = ' F32   ' / label",
                "TFORM1  = 'E'",
                "TTYPE2  = 'F64'",
                "TFORM2  = '1D'",
                "TTYPE3  = 'I16'",
                "TFORM3  = '1I'",
                "TTYPE4  = 'I32'",
                "TFORM4  = 'J'",
                "TTYPE5  = 'I64'",
                "TFORM5  = '1K'",
                "TTYPE6  = 'U8'",
                "TFORM6  = '1B'",
                "TTYPE7  = 'LABEL'",
                "TFORM7  = '5A'",
                "TTYPE8  = 'OBJECT'",
                "TFORM8  = '8A'",
                "TSCAL1  = 100D-2",
                "TZERO8  = -0E2",
            ],
            &row,
        )
    }

    fn set_card(bytes: &mut [u8], header: usize, key: &str, value: &str) {
        let cards = bytes[header..header + BLOCK].as_chunks_mut::<80>().0;
        let target = cards
            .iter_mut()
            .find(|card| std::str::from_utf8(&card[..8]).unwrap().trim_end() == key)
            .unwrap();
        *target = format!("{key:<8}= {value:<70}")
            .into_bytes()
            .try_into()
            .unwrap();
    }

    fn table_config() -> Config {
        Config {
            labels: vec!["LABEL".into()],
            objects: Some("OBJECT".into()),
            hdu: None,
        }
    }

    #[test]
    fn table_types_and_hdu_selection() {
        let mut bytes = empty_primary();
        bytes.extend(table_extension("O''Brien / stars"));
        let mut cfg = table_config();
        let (Data::Table(table, text), 2) = decode_with(&bytes, &cfg).unwrap() else {
            panic!("expected table")
        };
        assert_eq!(
            table.header,
            ["F32", "F64", "I16", "I32", "I64", "U8", "LABEL", "OBJECT"]
        );
        assert_eq!(
            table.rows[0],
            [
                "13421773/134217728",
                "3602879701896397/36028797018963968",
                "-123",
                "-456",
                "9223372036854775807",
                "255",
                "id",
                "object",
            ]
        );
        assert_eq!(table.labels, ["id"]);
        assert_eq!(table.objects, ["object"]);
        assert_eq!(text, BTreeSet::from(["LABEL".into(), "OBJECT".into()]));
        assert_eq!(
            decode_with(
                &bytes,
                &Config {
                    objects: None,
                    ..cfg.clone()
                }
            )
            .unwrap_err()
            .0,
            "FITS text column `OBJECT` must be pinned via `labels` or `objects`"
        );

        bytes.extend(table_extension("other"));
        assert!(
            decode_with(&bytes, &cfg)
                .unwrap_err()
                .0
                .contains("ambiguous")
        );
        for selection in [
            HduSelection::Index(2),
            HduSelection::Name("O'Brien / stars".into()),
        ] {
            cfg.hdu = Some(selection);
            assert!(matches!(
                decode_with(&bytes, &cfg),
                Ok((Data::Table(..), 2))
            ));
        }
        for selection in [
            HduSelection::Index(0),
            HduSelection::Index(4),
            HduSelection::Name("absent".into()),
        ] {
            cfg.hdu = Some(selection);
            assert!(decode_with(&bytes, &cfg).unwrap_err().0.contains("missing"));
        }
        set_card(&mut bytes, 3 * BLOCK, "EXTNAME", "'O''Brien / stars'");
        assert!(
            decode_with(&bytes, &cfg)
                .unwrap_err()
                .0
                .contains("duplicate FITS EXTNAME")
        );

        let mut bytes = hdu(
            &[
                "SIMPLE  = T",
                "BITPIX  = -32",
                "NAXIS   = 1",
                "NAXIS1  = 1",
                "EXTEND  = T",
            ],
            &1.5f32.to_be_bytes(),
        );
        bytes.extend(table_extension("other"));
        assert!(matches!(
            decode_with(&bytes, &Config::default()),
            Ok((Data::Dense(..), 1))
        ));
        assert_eq!(&*decode(&bytes).unwrap().data, &[1.5]);
        let cfg = Config {
            hdu: Some(HduSelection::Index(1)),
            ..Config::default()
        };
        assert!(matches!(
            decode_with(&bytes, &cfg),
            Ok((Data::Dense(..), 1))
        ));
        let cfg = Config {
            hdu: Some(HduSelection::Index(2)),
            ..table_config()
        };
        assert!(matches!(
            decode_with(&bytes, &cfg),
            Ok((Data::Table(..), 2))
        ));
        *bytes.last_mut().unwrap() = 1;
        assert!(decode(&bytes).unwrap_err().0.contains("padding"));
    }

    #[test]
    fn explicit_extension_can_skip_a_different_primary_image_type() {
        let mut bytes = hdu(
            &[
                "SIMPLE  = T",
                "BITPIX  = 16",
                "NAXIS   = 1",
                "NAXIS1  = 1",
                "EXTEND  = T",
                "BLANK   = -999",
            ],
            &1i16.to_be_bytes(),
        );
        bytes.extend(table_extension("stars"));
        assert!(decode(&bytes).is_err());
        let cfg = Config {
            hdu: Some(HduSelection::Name("stars".into())),
            ..table_config()
        };
        assert!(matches!(
            decode_with(&bytes, &cfg),
            Ok((Data::Table(..), 2))
        ));
    }

    #[test]
    fn refuses_malformed_binary_tables() {
        let mut valid = empty_primary();
        valid.extend(table_extension("stars"));
        for (key, value, message) in [
            ("TTYPE2", "'F32'", "duplicate FITS column name"),
            ("TTYPE2", "'   '", "empty FITS TTYPE"),
            ("TFORM2", "'2D'", "unsupported FITS TFORM"),
            ("TFORM2", "'1C'", "unsupported FITS TFORM"),
            ("TSCAL1", "1.00000000000000001", "unsupported FITS TSCAL"),
            ("TZERO8", "1E-1000", "unsupported FITS TZERO"),
            ("GCOUNT", "2", "GCOUNT"),
            ("PCOUNT", "1", "PCOUNT"),
            ("NAXIS2", "0", "non-ASCII FITS header card"),
        ] {
            let mut bytes = valid.clone();
            set_card(&mut bytes, BLOCK, key, value);
            assert!(
                decode_with(&bytes, &table_config())
                    .unwrap_err()
                    .0
                    .contains(message),
                "{key} {value}"
            );
        }
        for (card, message) in [
            ("TTYPE1  = 'duplicate'", "duplicate FITS keyword TTYPE1"),
            ("TTYPE9  = 'extra'", "extra FITS index"),
            ("TNULL1  = 0", "unsupported FITS TNULL"),
        ] {
            let mut bytes = valid.clone();
            let end = bytes[BLOCK..2 * BLOCK]
                .as_chunks::<80>()
                .0
                .iter()
                .position(|card| card.starts_with(b"END "))
                .unwrap()
                * 80
                + BLOCK;
            bytes[end..end + 80].copy_from_slice(format!("{card:<80}").as_bytes());
            bytes[end + 80..end + 160].copy_from_slice(format!("{:<80}", "END").as_bytes());
            assert!(
                decode_with(&bytes, &table_config())
                    .unwrap_err()
                    .0
                    .contains(message)
            );
        }
        for (offset, contents, message) in [
            (0, f32::INFINITY.to_be_bytes().to_vec(), "non-finite"),
            (4, f64::NAN.to_be_bytes().to_vec(), "non-finite"),
            (27, vec![0], "non-printable ASCII"),
        ] {
            let mut bytes = valid.clone();
            let start = 2 * BLOCK + offset;
            bytes[start..start + contents.len()].copy_from_slice(&contents);
            assert!(
                decode_with(&bytes, &table_config())
                    .unwrap_err()
                    .0
                    .contains(message)
            );
        }
        let mut duplicate = valid.clone();
        set_card(&mut duplicate, BLOCK, "NAXIS2", "2");
        duplicate.copy_within(2 * BLOCK..2 * BLOCK + 40, 2 * BLOCK + 40);
        let cfg = table_config();
        assert!(
            decode_with(&duplicate, &cfg)
                .unwrap_err()
                .0
                .contains("FITS row 2: duplicate row label `id`")
        );
        assert!(decode_with(&valid[..valid.len() - 1], &cfg).is_err());
        valid.push(0);
        assert!(
            decode_with(&valid, &cfg)
                .unwrap_err()
                .0
                .contains("truncated FITS header")
        );
        assert!(
            decode_with(b"version https://git-lfs.github.com/spec/v1\n", &cfg)
                .unwrap_err()
                .0
                .contains("Git LFS pointer")
        );
    }

    fn tiled(
        algorithm: &str,
        bitpix: i32,
        extra: &[&str],
        tiles: &[&[u8]],
        descriptor: &str,
    ) -> Vec<u8> {
        let word = if descriptor.contains('Q') { 8 } else { 4 };
        let int = |n: usize| (n as i64).to_be_bytes()[8 - word..].to_vec();
        let rows = format!("NAXIS2  = {}", tiles.len());
        let width = format!("NAXIS1  = {}", 2 * word);
        let heap_size = format!("PCOUNT  = {}", tiles.iter().map(|t| t.len()).sum::<usize>());
        let form = format!("TFORM1  = '{descriptor}'");
        let algorithm = format!("ZCMPTYPE= '{algorithm}'");
        let bitpix = format!("ZBITPIX = {bitpix}");
        let cards = [
            "XTENSION= 'BINTABLE'",
            "BITPIX  = 8",
            "NAXIS   = 2",
            &width,
            &rows,
            &heap_size,
            "GCOUNT  = 1",
            "TFIELDS = 1",
            "TTYPE1  = 'COMPRESSED_DATA'",
            &form,
            "ZIMAGE  = T",
            &algorithm,
            &bitpix,
        ];
        let mut table = Vec::new();
        let mut heap = Vec::new();
        for tile in tiles {
            table.extend(int(tile.len()));
            table.extend(int(heap.len()));
            heap.extend_from_slice(tile);
        }
        table.extend(heap);
        let mut fits = empty_primary();
        fits.extend(hdu(&[&cards, extra].concat(), &table));
        fits
    }

    // Independent gzip members generated by Python's gzip module from big-endian floats.
    const GZIP1: &[u8] = &[
        31, 139, 8, 0, 0, 0, 0, 0, 2, 255, 115, 96, 128, 0, 251, 7, 16, 26, 0, 105, 90, 136, 157,
        16, 0, 0, 0,
    ];
    const GZIP2: &[u8] = &[
        31, 139, 8, 0, 0, 0, 0, 0, 2, 255, 115, 176, 103, 120, 192, 128, 4, 0, 170, 32, 115, 244,
        16, 0, 0, 0,
    ];

    #[test]
    fn exact_lossless_tiles_and_edge_order() {
        let bytes = tiled(
            "NOCOMPRESS",
            8,
            &[
                "ZNAXIS  = 2",
                "ZNAXIS1 = 3",
                "ZNAXIS2 = 3",
                "ZTILE1  = 2",
                "ZTILE2  = 2",
            ],
            &[&[0, 1, 3, 4], &[2, 5], &[6, 7], &[8]],
            "1PB(4)",
        );
        let data = decode(&bytes).unwrap();
        assert_eq!(data.shape, [3, 3]);
        assert_eq!(&*data.data, &[0., 1., 2., 3., 4., 5., 6., 7., 8.]);
        assert!(data.exact);
        for (algorithm, compressed, quantization) in
            [("GZIP_1", GZIP1, "NO_DITHER"), ("GZIP_2", GZIP2, "NONE")]
        {
            let hdu = tiled(
                algorithm,
                -64,
                &[
                    "ZNAXIS  = 1",
                    "ZNAXIS1 = 2",
                    &format!("ZQUANTIZ= '{quantization}'"),
                ],
                &[compressed],
                "1QB",
            );
            let data = decode(&hdu).unwrap();
            assert_eq!(data.shape, [2]);
            assert_eq!(&*data.data, &[2., 0.5]);
            assert!(data.exact);
        }
        let mut rows = [0; 16].to_vec();
        rows[8..12].copy_from_slice(&2i32.to_be_bytes());
        rows.extend([0; 8]);
        rows.extend((-123i16).to_be_bytes());
        rows.extend(456i16.to_be_bytes());
        let mut file = empty_primary();
        file.extend(hdu(
            &[
                "XTENSION= 'BINTABLE'",
                "BITPIX  = 8",
                "NAXIS   = 2",
                "NAXIS1  = 16",
                "NAXIS2  = 1",
                "PCOUNT  = 12",
                "GCOUNT  = 1",
                "TFIELDS = 2",
                "THEAP   = 24",
                "TTYPE1  = 'COMPRESSED_DATA'",
                "TFORM1  = '1PB'",
                "TTYPE2  = 'UNCOMPRESSED_DATA'",
                "TFORM2  = '1PI(2)'",
                "ZIMAGE  = T",
                "ZCMPTYPE= 'NOCOMPRESS'",
                "ZBITPIX = 16",
                "ZNAXIS  = 1",
                "ZNAXIS1 = 2",
            ],
            &rows,
        ));
        assert_eq!(&*decode(&file).unwrap().data, &[-123., 456.]);
    }

    #[test]
    fn rice_widths_and_block_modes_match_cfitsio() {
        // Compressed by CFITSIO's fits_rcomp_byte, fits_rcomp_short and fits_rcomp.
        let cases: [(i32, usize, &[u8], &[f64]); 4] = [
            (
                8,
                1,
                &[248, 82, 81, 128, 73, 0],
                &[248., 249., 250., 250., 247., 255., 0., 1.],
            ),
            (
                16,
                2,
                &[
                    131, 0, 240, 0, 0, 96, 16, 0, 41, 248, 218, 73, 128, 0, 15, 175, 96, 0, 32,
                ],
                &[-32000., 32767., -32768., 12345., -32123., -32123., 0., 1.],
            ),
            (
                32,
                4,
                &[
                    0, 0, 0, 0, 208, 0, 0, 0, 7, 255, 255, 255, 240, 0, 0, 0, 23, 255, 252, 252,
                    104, 0, 10, 219, 56, 0, 0, 0, 0, 0, 7, 215, 176, 0, 0, 0, 16,
                ],
                &[
                    0.,
                    2147483647.,
                    -2147483648.,
                    12345.,
                    -32123.,
                    -32123.,
                    0.,
                    1.,
                ],
            ),
            (32, 4, &[0, 0, 0, 23, 0, 0], &[23.; 34]),
        ];
        for (bitpix, width, compressed, expected) in cases {
            let extra = [
                "ZNAXIS  = 1",
                &format!("ZNAXIS1 = {}", expected.len()),
                "ZNAME1  = 'BLOCKSIZE'",
                "ZVAL1   = 32",
                "ZNAME2  = 'BYTEPIX'",
                &format!("ZVAL2   = {width}"),
            ];
            assert_eq!(
                &*decode(&tiled("RICE_1", bitpix, &extra, &[compressed], "PB"))
                    .unwrap()
                    .data,
                expected
            );
            assert!(
                decode(&tiled(
                    "RICE_1",
                    bitpix,
                    &extra,
                    &[&compressed[..compressed.len() - 1]],
                    "PB"
                ))
                .is_err()
            );
        }
    }

    #[test]
    fn refuses_aliased_compressed_tile_descriptors() {
        let mut file = tiled(
            "GZIP_1",
            -64,
            &["ZNAXIS  = 2", "ZNAXIS1 = 2", "ZNAXIS2 = 8"],
            &[GZIP1; 8],
            "1PB",
        );
        set_card(&mut file, BLOCK, "PCOUNT", &GZIP1.len().to_string());
        let heap_end = 2 * BLOCK + 8 * 8 + GZIP1.len();
        file[heap_end..].fill(0);
        for row in file[2 * BLOCK..2 * BLOCK + 8 * 8].as_chunks_mut::<8>().0 {
            row[4..].fill(0);
        }
        let error = decode(&file).unwrap_err();
        assert_eq!(
            error.0,
            "FITS tile 2 overlaps tile 1 in the FITS heap; each tile must occupy distinct bytes"
        );
    }

    #[test]
    fn checks_heap_overlap_across_tile_columns_independently_of_row_order() {
        let mut rows = Vec::new();
        for (count, offset) in [(4i32, 0i32), (0, 0), (0, 0), (2, 3)] {
            rows.extend(count.to_be_bytes());
            rows.extend(offset.to_be_bytes());
        }
        rows.extend([0, 1, 0, 2, 0, 3, 0, 4]);
        let mut file = empty_primary();
        file.extend(hdu(
            &[
                "XTENSION= 'BINTABLE'",
                "BITPIX  = 8",
                "NAXIS   = 2",
                "NAXIS1  = 16",
                "NAXIS2  = 2",
                "PCOUNT  = 8",
                "GCOUNT  = 1",
                "TFIELDS = 2",
                "TTYPE1  = 'COMPRESSED_DATA'",
                "TFORM1  = '1PB'",
                "TTYPE2  = 'UNCOMPRESSED_DATA'",
                "TFORM2  = '1PI'",
                "ZIMAGE  = T",
                "ZCMPTYPE= 'NOCOMPRESS'",
                "ZBITPIX = 16",
                "ZNAXIS  = 2",
                "ZNAXIS1 = 2",
                "ZNAXIS2 = 2",
            ],
            &rows,
        ));
        let error = decode(&file).unwrap_err();
        assert_eq!(
            error.0,
            "FITS tile 2 overlaps tile 1 in the FITS heap; each tile must occupy distinct bytes"
        );

        file[2 * BLOCK + 28..2 * BLOCK + 32].copy_from_slice(&4i32.to_be_bytes());
        assert_eq!(&*decode(&file).unwrap().data, &[1., 2., 3., 4.]);

        file[2 * BLOCK + 4..2 * BLOCK + 8].copy_from_slice(&4i32.to_be_bytes());
        file[2 * BLOCK + 28..2 * BLOCK + 32].copy_from_slice(&0i32.to_be_bytes());
        assert_eq!(&*decode(&file).unwrap().data, &[3., 4., 1., 2.]);
    }

    #[test]
    fn accepts_highly_compressible_gzip_tiles_at_their_stored_pixel_width() {
        // gzip.compress(bytes(1 << 18), mtime=0)
        let mut mask = Vec::from([
            31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 237, 193, 49, 1, 0, 0, 0, 194, 160, 245, 79, 237,
            109, 7, 160,
        ]);
        mask.extend([0; 254]);
        mask.extend([222, 0, 34, 234, 14, 226, 0, 0, 4, 0]);

        // gzip.compress(bytes(1 << 23), mtime=0), with a 1026:1 expansion ratio.
        let mut float = Vec::from([
            31, 139, 8, 0, 0, 0, 0, 0, 0, 255, 236, 193, 1, 1, 0, 0, 0, 128, 144, 254, 175, 238, 8,
            10,
        ]);
        float.extend([0; 4094]);
        float.extend([128, 219, 131, 3, 2, 0, 0, 0, 0, 33, 255, 95, 55, 36]);
        float.extend([0; 4033]);
        float.extend([156, 5, 69, 188, 210, 26, 0, 0, 128, 0]);

        for (bitpix, pixels, compressed) in [(8, 1 << 18, mask), (-64, 1 << 20, float)] {
            let file = tiled(
                "GZIP_1",
                bitpix,
                &["ZNAXIS  = 1", &format!("ZNAXIS1 = {pixels}")],
                &[&compressed],
                "1PB",
            );
            let data = decode(&file).unwrap();
            assert_eq!(data.shape, [pixels]);
            assert_eq!(data.data.len(), pixels);
            assert!(data.data.iter().all(|&pixel| pixel == 0.));
        }
    }

    #[test]
    fn refuses_tiled_image_dimensions_beyond_decoding_budgets() {
        for (width, message) in [
            (
                131_073,
                "tiled FITS image expands 27 compressed heap bytes to 1048584 bytes, exceeding Plumb's 2048:1 limit; store it with smaller tiles or uncompressed",
            ),
            (
                4_194_305,
                "tiled FITS tile requires 33554440 bytes, exceeding Plumb's per-tile limit of 33554432 bytes",
            ),
            (
                16_777_217,
                "tiled FITS image has 16777217 pixels, exceeding Plumb's limit of 16777216 pixels",
            ),
        ] {
            let file = tiled(
                "GZIP_1",
                -64,
                &["ZNAXIS  = 1", &format!("ZNAXIS1 = {width}")],
                &[GZIP1],
                "1PB",
            );
            let error = decode(&file).unwrap_err();
            assert_eq!(error.0, message);
        }
    }

    #[test]
    fn refuses_corrupt_tile_data_and_metadata() {
        let axis = ["ZNAXIS  = 1", "ZNAXIS1 = 2"];
        let file = |algorithm, extra: &[&str], tile: &[u8]| {
            tiled(algorithm, -64, &[&axis[..], extra].concat(), &[tile], "1PB")
        };
        for (extra, message) in [
            ("ZQUANTIZ= 'SUBTRACTIVE_DITHER_1'", "ZQUANTIZ"),
            ("ZSCALE  = 1.0000000000000001", "ZSCALE"),
            ("ZZERO   = 0.001", "ZZERO"),
            ("ZTILE1  = 1", "tile grid"),
        ] {
            assert!(
                decode(&file("GZIP_1", &[extra], GZIP1))
                    .unwrap_err()
                    .0
                    .contains(message)
            );
        }
        for algorithm in ["PLIO_1", "HCOMPRESS_1", "RICE_1"] {
            assert!(decode(&file(algorithm, &[], GZIP1)).is_err());
        }
        for (index, message) in [(GZIP1.len() - 8, "CRC32"), (GZIP1.len() - 4, "ISIZE")] {
            let mut corrupt = GZIP1.to_vec();
            corrupt[index] ^= 1;
            assert!(
                decode(&file("GZIP_1", &[], &corrupt))
                    .unwrap_err()
                    .0
                    .contains(message)
            );
        }
        assert!(decode(&file("GZIP_1", &[], &GZIP1[..18])).is_err());
        let mut corrupted = file("GZIP_1", &[], GZIP1);
        corrupted[2 * BLOCK + 4..2 * BLOCK + 8].copy_from_slice(&i32::MAX.to_be_bytes());
        assert!(
            decode(&corrupted)
                .unwrap_err()
                .0
                .contains("outside the FITS heap")
        );
        let mut truncated_descriptor = file("GZIP_1", &[], GZIP1);
        set_card(&mut truncated_descriptor, BLOCK, "TFORM1", "'1QB'");
        assert!(
            decode(&truncated_descriptor)
                .unwrap_err()
                .0
                .contains("column widths do not match NAXIS1")
        );
        let mut quantized = file("GZIP_1", &["ZQUANTIZ= 'NO_DITHER'"], GZIP1);
        set_card(&mut quantized, BLOCK, "TTYPE1", "'ZSCALE'");
        assert!(
            decode(&quantized)
                .unwrap_err()
                .0
                .contains("unsupported tile column")
        );
        let mut nonfinite = f64::INFINITY.to_be_bytes().to_vec();
        nonfinite.extend([0; 8]);
        assert!(
            decode(&file("NOCOMPRESS", &[], &nonfinite))
                .unwrap_err()
                .0
                .contains("non-finite")
        );
        assert!(
            decode(&file("NOCOMPRESS", &[], &[0; 15]))
                .unwrap_err()
                .0
                .contains("decoded size")
        );
        let mut bad_padding = file("GZIP_1", &[], GZIP1);
        *bad_padding.last_mut().unwrap() = 1;
        assert!(decode(&bad_padding).unwrap_err().0.contains("padding"));
    }
}
