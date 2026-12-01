use super::{DataError, DenseArtifact, reject_lfs_pointer};
use std::collections::BTreeSet;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Config {
    pub delimiter: char,
    pub layout: Layout,
    pub labels: Vec<String>,
    pub objects: Option<String>,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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
pub enum Data {
    Table {
        header: Vec<String>,
        rows: Vec<Vec<String>>,
        labels: Vec<String>,
        objects: Vec<String>,
    },
    Dense(DenseArtifact, Option<(usize, usize)>),
}

fn err(s: &str) -> DataError {
    DataError(s.into())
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

pub fn decode(bytes: &[u8], cfg: &Config) -> Result<Data, DataError> {
    reject_lfs_pointer(bytes)?;
    let text = std::str::from_utf8(bytes).map_err(|_| err("invalid UTF-8"))?;
    if text.starts_with('\u{feff}') || text.contains('"') {
        return Err(err("BOM and quoted fields are unsupported"));
    }
    let crlf = text.contains("\r\n");
    if crlf
        && text
            .match_indices('\n')
            .any(|(i, _)| i == 0 || text.as_bytes()[i - 1] != b'\r')
    {
        return Err(err("mixed line endings"));
    }
    let eol = if crlf { "\r\n" } else { "\n" };
    let body = text.strip_suffix(eol).unwrap_or(text);
    let mut lines = body.split(eol);
    if cfg.layout == Layout::Table {
        let header = fields(lines.next().unwrap_or(""), cfg)?;
        if header.iter().collect::<BTreeSet<_>>().len() != header.len() {
            return Err(err("duplicate table header"));
        }
        let col = |name: &str| {
            header
                .iter()
                .position(|s| *s == name)
                .ok_or_else(|| DataError(format!("missing column {name}")))
        };
        let label_cols = cfg
            .labels
            .iter()
            .map(|s| col(s))
            .collect::<Result<Vec<_>, _>>()?;
        let obj = cfg.objects.as_deref().map(col).transpose()?;
        let mut seen = BTreeSet::new();
        let (mut rows, mut labels, mut objects) = (Vec::new(), Vec::new(), Vec::new());
        for line in lines {
            let cells = fields(line, cfg)?;
            if cells.len() != header.len() {
                return Err(err("ragged table"));
            }
            for (i, s) in cells.iter().enumerate() {
                if Some(i) != obj && !label_cols.contains(&i) && !decimal(s) {
                    return Err(DataError(format!(
                        "invalid decimal in column {}",
                        header[i]
                    )));
                }
            }
            if !label_cols.is_empty() {
                let id = label_cols
                    .iter()
                    .map(|&i| cells[i])
                    .collect::<Vec<_>>()
                    .join("/");
                if !seen.insert(id.clone()) {
                    return Err(err("duplicate CSV row label"));
                }
                labels.push(id);
            }
            if let Some(i) = obj {
                objects.push(cells[i].to_string())
            }
            rows.push(cells.into_iter().map(str::to_owned).collect());
        }
        if rows.is_empty() {
            return Err(err("empty table"));
        }
        return Ok(Data::Table {
            header: header.into_iter().map(str::to_owned).collect(),
            rows,
            labels,
            objects,
        });
    }
    if !cfg.labels.is_empty() || cfg.objects.is_some() {
        return Err(err("labels and objects require a table"));
    }
    let mut data = Vec::new();
    let mut lexemes = Vec::new();
    let mut width = None;
    let mut height = 0usize;
    let mut prefix = None;
    for line in lines {
        let cells = fields(line, cfg)?;
        if cfg.layout == Layout::Matrix && *width.get_or_insert(cells.len()) != cells.len() {
            return Err(err("ragged matrix"));
        }
        height += 1;
        for s in cells {
            if cfg.layout == Layout::CountPrefixed && prefix.is_none() {
                prefix = Some(
                    s.parse::<usize>()
                        .ok()
                        .filter(|n| *n > 0 && n.checked_mul(*n).is_some())
                        .ok_or_else(|| err("invalid matrix count"))?,
                );
                continue;
            }
            if !decimal(s) {
                return Err(err("invalid matrix decimal"));
            }
            let v = s
                .parse::<f64>()
                .map_err(|_| err("invalid binary64 decimal"))?;
            let nonzero = s
                .split(['e', 'E'])
                .next()
                .unwrap_or_default()
                .bytes()
                .any(|b| matches!(b, b'1'..=b'9'));
            if !v.is_finite() || (nonzero && (v == 0. || v.is_subnormal())) {
                return Err(err("decimal exceeds normal binary64 range"));
            }
            lexemes.push(s);
            data.push(v);
        }
    }
    let shape = if let Some(n) = prefix {
        if n * n != data.len() {
            return Err(err("count prefix does not match matrix length"));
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
                        && normalized(lexemes[a]) != normalized(lexemes[b]))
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

fn fields<'a>(line: &'a str, cfg: &Config) -> Result<Vec<&'a str>, DataError> {
    if line.trim().is_empty() || line.contains('\r') {
        return Err(err("blank line or bare carriage return"));
    }
    let cells: Vec<_> = if cfg.delimiter == ' ' && cfg.layout != Layout::Table {
        line.split_ascii_whitespace().collect()
    } else {
        line.split(cfg.delimiter).collect()
    };
    if cells.iter().any(|c| {
        c.is_empty()
            || c.trim() != *c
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
            .any(|w| c.eq_ignore_ascii_case(w))
    }) {
        return Err(err("empty, nonfinite or padded field"));
    }
    Ok(cells)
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
            "a\n\"3\"",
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
}
