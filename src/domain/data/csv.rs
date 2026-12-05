use super::{DataError, DenseArtifact, RowIdentity, TableData, reject_lfs_pointer};
use crate::domain::names::closest_names;
use std::borrow::Cow;
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Config {
    pub delimiter: char,
    pub layout: Layout,
    pub labels: Vec<String>,
    pub objects: Option<String>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Layout {
    Table,
    Matrix,
    CountPrefixed,
}
impl Default for Config {
    fn default() -> Self {
        Self {
            delimiter: ',',
            layout: Layout::Table,
            labels: vec![],
            objects: None,
        }
    }
}
#[derive(Debug)]
pub enum Data<'a> {
    Table(TableData),
    Dense(DenseArtifact, Option<(usize, usize)>, Vec<Cow<'a, str>>),
}

fn err(s: &str) -> DataError {
    DataError(s.into())
}

fn field_error(line_no: usize, col: usize, reason: &str) -> DataError {
    DataError(format!("CSV line {line_no}, column {col}: {reason}"))
}

fn wrong_column_count(line_no: usize, got: usize, expected: usize) -> DataError {
    DataError(format!(
        "CSV line {line_no} has {got} columns, expected {expected}"
    ))
}

fn decimal(s: &str) -> bool {
    let unsigned = s.strip_prefix(['+', '-']).unwrap_or(s);
    let (mantissa, exp) = unsigned.split_once(['e', 'E']).unwrap_or((unsigned, "0"));
    let exp = exp.strip_prefix(['+', '-']).unwrap_or(exp);
    let (int, frac) = mantissa.split_once('.').unwrap_or((mantissa, ""));
    !exp.is_empty()
        && exp.bytes().all(|b| b.is_ascii_digit())
        && !(int.is_empty() && frac.is_empty())
        && int.bytes().chain(frac.bytes()).all(|b| b.is_ascii_digit())
}

pub(crate) fn column_help<'a>(name: &str, columns: impl IntoIterator<Item = &'a str>) -> String {
    let columns: Vec<_> = columns.into_iter().collect();
    let suggestion = closest_names(name, columns.iter().copied(), 1)
        .first()
        .map_or_else(String::new, |closest| format!("did you mean `{closest}`? "));
    let available = columns
        .iter()
        .map(|c| format!("`{c}`"))
        .collect::<Vec<_>>()
        .join(", ");
    format!("{suggestion}available columns: {available}")
}

pub(super) fn row_identity<S: AsRef<str>>(
    header: &[S],
    labels: &[String],
    objects: Option<&str>,
) -> Result<RowIdentity, DataError> {
    RowIdentity::new(header, labels, objects).map_err(|error| {
        let columns = || header.iter().map(AsRef::as_ref);
        let missing = labels
            .iter()
            .map(String::as_str)
            .chain(objects)
            .find(|&name| !columns().any(|column| column == name));
        match missing {
            Some(name) => DataError(format!("{error}. {}", column_help(name, columns()))),
            None => error,
        }
    })
}

pub fn decode<'a>(bytes: &'a [u8], cfg: &Config) -> Result<Data<'a>, DataError> {
    reject_lfs_pointer(bytes)?;
    let text = std::str::from_utf8(bytes).map_err(|_| err("invalid UTF-8"))?;
    if text.starts_with('\u{feff}') {
        return Err(err("CSV line 1: byte order mark is unsupported"));
    }
    let crlf = text.contains("\r\n");
    if crlf
        && let Some((index, _)) = text
            .match_indices('\n')
            .enumerate()
            .find(|&(_, (i, _))| i == 0 || text.as_bytes()[i - 1] != b'\r')
    {
        return Err(DataError(format!(
            "CSV line {}: mixed line endings",
            index + 1
        )));
    }
    let eol = if crlf { "\r\n" } else { "\n" };
    let body = text.strip_suffix(eol).unwrap_or(text);
    let mut lines = body.split(eol).enumerate().map(|(i, line)| (i + 1, line));
    if cfg.layout == Layout::Table {
        let (_, header_line) = lines.next().unwrap();
        let header = fields(header_line, 1, cfg)?;
        let mut headers = BTreeSet::new();
        for (i, name) in header.iter().enumerate() {
            if !headers.insert(name) {
                return Err(field_error(
                    1,
                    i + 1,
                    &format!("duplicate table header `{name}`"),
                ));
            }
        }
        let mut identity = row_identity(&header, &cfg.labels, cfg.objects.as_deref())
            .map_err(|e| DataError(format!("CSV line 1: {e}")))?;
        let mut rows = Vec::new();
        for (line_no, line) in lines {
            let cells = fields(line, line_no, cfg)?;
            if cells.len() != header.len() {
                return Err(wrong_column_count(line_no, cells.len(), header.len()));
            }
            for (i, s) in cells.iter().enumerate() {
                if !identity.is_metadata(i) && !decimal(s) {
                    return Err(DataError(format!(
                        "CSV line {line_no}, column `{}`: invalid decimal `{s}`",
                        header[i]
                    )));
                }
            }
            identity.push(&cells, format_args!("CSV line {line_no}"))?;
            rows.push(cells.into_iter().map(Cow::into_owned).collect());
        }
        if rows.is_empty() {
            return Err(err(
                "CSV line 1: table header must be followed by at least one data row",
            ));
        }
        Ok(Data::Table(identity.finish(
            header.into_iter().map(Cow::into_owned).collect(),
            rows,
        )))
    } else {
        decode_matrix(lines, cfg)
    }
}

fn decode_matrix<'a>(
    lines: impl Iterator<Item = (usize, &'a str)>,
    cfg: &Config,
) -> Result<Data<'a>, DataError> {
    if !cfg.labels.is_empty() || cfg.objects.is_some() {
        return Err(err("labels and objects require a table"));
    }
    let mut data = Vec::new();
    let mut lexemes = Vec::new();
    let mut width = None;
    let mut height = 0usize;
    let mut prefix = None;
    for (line_no, line) in lines {
        let cells = fields(line, line_no, cfg)?;
        if cfg.layout == Layout::Matrix {
            let expected = *width.get_or_insert(cells.len());
            if cells.len() != expected {
                return Err(wrong_column_count(line_no, cells.len(), expected));
            }
        }
        height += 1;
        for (i, s) in cells.into_iter().enumerate() {
            let col = i + 1;
            if cfg.layout == Layout::CountPrefixed && prefix.is_none() {
                prefix = Some(
                    s.parse::<usize>()
                        .ok()
                        .filter(|n| *n > 0 && n.checked_mul(*n).is_some())
                        .ok_or_else(|| field_error(line_no, col, "matrix count must be a positive integer whose square fits in a machine word"))?,
                );
                continue;
            }
            let invalid_decimal = || {
                DataError(format!(
                    "CSV matrix line {line_no}, column {col}: invalid decimal `{s}`"
                ))
            };
            if !decimal(&s) {
                return Err(invalid_decimal());
            }
            let v = s.parse::<f64>().map_err(|_| invalid_decimal())?;
            let nonzero = s
                .split(['e', 'E'])
                .next()
                .unwrap_or_default()
                .bytes()
                .any(|b| matches!(b, b'1'..=b'9'));
            if !v.is_finite() || (nonzero && (v == 0. || v.is_subnormal())) {
                return Err(field_error(
                    line_no,
                    col,
                    &format!("decimal `{s}` exceeds the normal binary64 range"),
                ));
            }
            lexemes.push(s);
            data.push(v);
        }
    }
    let shape = if let Some(n) = prefix {
        if n * n != data.len() {
            return Err(DataError(format!(
                "CSV line 1, column 1: matrix count {n} requires {} values, found {}",
                n * n,
                data.len()
            )));
        }
        vec![n, n]
    } else {
        vec![height, width.ok_or_else(|| err("empty matrix"))?]
    };
    let n = shape[0];
    let asymmetric = (n == shape[1])
        .then(|| {
            (0..n).find_map(|i| {
                (0..i).find_map(|j| {
                    let (a, b) = (i * n + j, j * n + i);
                    (data[a].to_bits() == data[b].to_bits()
                        && lexemes[a] != lexemes[b]
                        && data[a] != 0.
                        && normalized(&lexemes[a]) != normalized(&lexemes[b]))
                    .then_some((i, j))
                })
            })
        })
        .flatten();
    Ok(Data::Dense(
        DenseArtifact {
            shape,
            data: data.into(),
            exact: false,
        },
        asymmetric,
        lexemes,
    ))
}

fn normalized(s: &str) -> (String, i128) {
    let unsigned = s.trim_start_matches(['+', '-']);
    let (m, e) = unsigned.split_once(['e', 'E']).unwrap_or((unsigned, "0"));
    let (whole, frac) = m.split_once('.').unwrap_or((m, ""));
    let digits = format!("{whole}{frac}");
    let trim = digits.trim_end_matches('0');
    let sign = if s.starts_with('-') { "-" } else { "" };
    (
        format!("{sign}{}", trim.trim_start_matches('0')),
        e.parse::<i128>().expect("normal decimal exponent") - frac.len() as i128
            + (digits.len() - trim.len()) as i128,
    )
}

fn fields<'a>(
    mut line: &'a str,
    line_no: usize,
    cfg: &Config,
) -> Result<Vec<Cow<'a, str>>, DataError> {
    if line.contains('\r') {
        return Err(DataError(format!(
            "CSV line {line_no}: bare carriage return"
        )));
    }
    if line.trim().is_empty() {
        return Err(DataError(format!("CSV line {line_no}: blank line")));
    }
    let whitespace = cfg.delimiter == ' ' && cfg.layout != Layout::Table;
    let mut trailing_padding = false;
    if whitespace {
        let left = line.trim_ascii_start();
        if left.len() != line.len() && left.starts_with('"') {
            return Err(field_error(line_no, 1, "whitespace before opening quote"));
        }
        line = left.trim_ascii_end();
        trailing_padding = line.len() != left.len();
    }
    let mut cells = Vec::new();
    loop {
        let col = cells.len() + 1;
        let (value, rest) = if let Some(quoted) = line.strip_prefix('"') {
            let (value, rest) = quoted_field(quoted).ok_or_else(|| {
                field_error(
                    line_no,
                    col,
                    "unclosed quote; quoted fields must stay on one line",
                )
            })?;
            if rest.is_empty() && trailing_padding {
                return Err(field_error(line_no, col, "whitespace after closing quote"));
            }
            (value, rest)
        } else {
            let end = if whitespace {
                line.find(|c: char| c.is_ascii_whitespace())
            } else {
                line.find(cfg.delimiter)
            }
            .unwrap_or(line.len());
            let (value, rest) = line.split_at(end);
            if value.contains('"') {
                return Err(field_error(line_no, col, "quote inside an unquoted field"));
            }
            if value.trim() != value {
                return Err(field_error(
                    line_no,
                    col,
                    "unquoted field has leading or trailing whitespace",
                ));
            }
            (Cow::Borrowed(value), rest)
        };
        cells.push(checked_field(value, line_no, col)?);
        if rest.is_empty() {
            return Ok(cells);
        }
        line = if whitespace && rest.starts_with(|c: char| c.is_ascii_whitespace()) {
            rest.trim_ascii_start()
        } else {
            rest.strip_prefix(cfg.delimiter)
                .ok_or_else(|| {
                    let unexpected = rest.chars().next().unwrap();
                    field_error(line_no, col, &format!("unexpected character {unexpected:?} after closing quote; expected a delimiter"))
                })?
        };
    }
}

fn quoted_field(mut field: &str) -> Option<(Cow<'_, str>, &str)> {
    let mut unescaped = None::<String>;
    loop {
        let (part, tail) = field.split_once('"')?;
        if let Some(rest) = tail.strip_prefix('"') {
            let value = unescaped.get_or_insert_with(String::new);
            value.push_str(part);
            value.push('"');
            field = rest;
        } else {
            let value = match unescaped {
                Some(mut value) => {
                    value.push_str(part);
                    Cow::Owned(value)
                }
                None => Cow::Borrowed(part),
            };
            return Some((value, tail));
        }
    }
}

fn checked_field(
    value: Cow<'_, str>,
    line_no: usize,
    col: usize,
) -> Result<Cow<'_, str>, DataError> {
    if value.trim().is_empty()
        || [
            "nan",
            "inf",
            "+inf",
            "-inf",
            "infinity",
            "+infinity",
            "-infinity",
        ]
        .iter()
        .any(|w| value.trim().eq_ignore_ascii_case(w))
    {
        return Err(field_error(line_no, col, "empty or non-finite value"));
    }
    Ok(value)
}
