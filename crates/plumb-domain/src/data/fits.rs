use super::{DataError, DenseArtifact, TableData, csv::row_identity, reject_lfs_pointer};
use num_rational::BigRational;
use std::collections::{BTreeMap, BTreeSet};

#[doc(hidden)]
pub const BLOCK: usize = 2880;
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

#[derive(Clone, Debug)]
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

/// Resolve an extension name or implicit selection without decoding any cells.
pub fn hdu_index(bytes: &[u8], cfg: &Config) -> Result<usize, DataError> {
    select_hdu(bytes, cfg).map(|(_, index)| index + 1)
}

fn select_hdu<'a>(bytes: &'a [u8], cfg: &Config) -> Result<(Vec<Hdu<'a>>, usize), DataError> {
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
    Ok((hdus, index))
}

pub fn decode_with(bytes: &[u8], cfg: &Config) -> Result<(Data, usize), DataError> {
    let (hdus, index) = select_hdu(bytes, cfg)?;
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
