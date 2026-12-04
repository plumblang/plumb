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

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn table_and_matrix_fail_closed() {
        let cfg = Config::default();
        for text in [
            "a,a\n1,2",
            "a,b\n1",
            "a,b\nNaN,1",
            "a\r\n1\n",
            "a\n\n",
            "a,b\n1,",
            "\u{feff}a\n1",
        ] {
            assert!(decode(text.as_bytes(), &cfg).is_err(), "{text:?}");
        }
        let spaces = Config {
            delimiter: ' ',
            ..cfg.clone()
        };
        assert!(decode(b"a b\n1 2", &spaces).is_ok());
        assert!(decode(b"a b\n1  2", &spaces).is_err());
        let cfg = Config {
            layout: Layout::CountPrefixed,
            delimiter: ' ',
            ..cfg
        };
        assert!(decode(b"2\n1\n0\n0\n1", &cfg).is_ok());
        assert!(decode(b"3\n1 0\n0 1", &cfg).is_err());
    }
    #[test]
    fn quoted_fields_preserve_data_and_unescape_once() {
        let cfg = Config {
            labels: vec!["row,id".into()],
            objects: Some("object".into()),
            ..Config::default()
        };
        let bytes = concat!(
            r#""row,id",object,"flux""#,
            "\r\n",
            r#""NGC 4258, maser","name ""A""","1.25""#,
            "\r\n"
        )
        .as_bytes();
        let Data::Table(table) = decode(bytes, &cfg).unwrap() else {
            panic!("expected table");
        };
        assert_eq!(table.header, ["row,id", "object", "flux"]);
        assert_eq!(table.labels, ["NGC 4258, maser"]);
        assert_eq!(table.objects, ["name \"A\""]);
        assert_eq!(table.rows[0], ["NGC 4258, maser", "name \"A\"", "1.25"]);
    }

    #[test]
    fn quoted_matrices_preserve_lexemes_and_decimal_symmetry() {
        let cfg = Config {
            layout: Layout::Matrix,
            ..Config::default()
        };
        let Data::Dense(dense, asymmetric, lexemes) = decode(
            concat!(r#""2","1.0000000000000000001""#, "\n", r#"1,"2""#).as_bytes(),
            &cfg,
        )
        .unwrap() else {
            panic!("expected matrix");
        };
        assert_eq!(&*dense.data, &[2., 1., 1., 2.]);
        assert!(!dense.exact);
        assert_eq!(asymmetric, Some((1, 0)));
        assert_eq!(lexemes, ["2", "1.0000000000000000001", "1", "2"]);
        let cfg = Config {
            layout: Layout::CountPrefixed,
            delimiter: ' ',
            ..cfg
        };
        let Data::Dense(dense, None, _) = decode(
            concat!(r#""2""#, "\n", r#"1 "0""#, "\n", r#""0" 1"#).as_bytes(),
            &cfg,
        )
        .unwrap() else {
            panic!("expected symmetric count-prefixed matrix");
        };
        assert_eq!(dense.shape, [2, 2]);
    }

    #[test]
    fn refuses_bad_quoting_and_identity() {
        let cfg = Config {
            labels: vec!["id".into()],
            ..Config::default()
        };
        for (bytes, error) in [
            ("id,v\na,\"1", "CSV line 2, column 2: unclosed quote"),
            (
                "id,v\n\"a\nb\",1",
                "CSV line 2, column 1: unclosed quote; quoted fields must stay on one line",
            ),
            (
                "id,v\na,\"1\"q",
                "CSV line 2, column 2: unexpected character 'q' after closing quote",
            ),
            (
                "id,v\na,\"1\" ",
                "CSV line 2, column 2: unexpected character ' ' after closing quote",
            ),
            (
                "id,v\na, \"1\"",
                "CSV line 2, column 2: quote inside an unquoted field",
            ),
            (
                "id,v\na,1\"2",
                "CSV line 2, column 2: quote inside an unquoted field",
            ),
            (
                "id,v\na, 1",
                "CSV line 2, column 2: unquoted field has leading or trailing whitespace",
            ),
            (
                "id,v\na,\" 1\"",
                "CSV line 2, column `v`: invalid decimal ` 1`",
            ),
            (
                "id,v\na,\"NaN\"",
                "CSV line 2, column 2: empty or non-finite value",
            ),
            (
                "id,v\na,",
                "CSV line 2, column 2: empty or non-finite value",
            ),
            ("id,v\na", "CSV line 2 has 1 columns, expected 2"),
            (
                "id,\"id\"\na,1",
                "CSV line 1, column 2: duplicate table header `id`",
            ),
            ("v\n1", "CSV line 1: missing column `id`"),
            ("id,v\n\"a\",1\na,2", "CSV line 3: duplicate row label `a`"),
            ("id,v\r\na,1\nb,2", "CSV line 2: mixed line endings"),
            ("id,v\na,1\r", "CSV line 2: bare carriage return"),
            ("\u{feff}id,v\na,1", "byte order mark"),
            (
                "version https://git-lfs.github.com/spec/v1\n",
                "Git LFS pointer",
            ),
        ] {
            let detail = decode(bytes.as_bytes(), &cfg).unwrap_err().0;
            assert!(detail.contains(error), "{bytes:?}: {detail}");
        }
    }

    #[test]
    fn identifies_matrix_rows_and_columns_in_errors() {
        let cfg = Config {
            layout: Layout::Matrix,
            ..Config::default()
        };
        for (input, expected) in [
            ("1,2\r\n3", "CSV line 2 has 1 columns, expected 2"),
            (
                "1,2\r\n3,4x",
                "CSV matrix line 2, column 2: invalid decimal `4x`",
            ),
            (
                "1,2\n3,1e309",
                "CSV line 2, column 2: decimal `1e309` exceeds the normal binary64 range",
            ),
        ] {
            assert_eq!(decode(input.as_bytes(), &cfg).unwrap_err().0, expected);
        }
    }
}
