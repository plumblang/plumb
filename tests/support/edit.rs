//! Single-purpose source splicer. Edits are located textually inside one named item, so the harness
//! never depends on the parser under test. Every target must match exactly once, otherwise the
//! fixture is broken and the edit panics with `HARNESS:`.

use std::ops::Range;

const ITEM_KEYWORDS: &[&str] = &[
    "import",
    "assumption",
    "artifact",
    "table",
    "nuisance",
    "measurement",
    "inference",
    "prediction",
    "role",
    "theory",
    "rule",
    "roles",
    "assumptions",
    "audit",
    "condition",
    "def",
    "claim",
    "compare",
    "scope",
];

type Splice = Box<dyn Fn(&str) -> String>;

pub struct Edit {
    pub label: String,
    splice: Splice,
}

impl Edit {
    fn new(label: impl Into<String>, splice: impl Fn(&str) -> String + 'static) -> Edit {
        Edit {
            label: label.into(),
            splice: Box::new(splice),
        }
    }

    pub fn apply(&self, source: &str) -> String {
        let out = (self.splice)(source);
        assert!(
            out != source,
            "HARNESS: edit `{}` changed nothing",
            self.label
        );
        out
    }

    /// Apply several edits in order as one edit.
    pub fn chain(edits: Vec<Edit>) -> Edit {
        let label = edits
            .iter()
            .map(|e| e.label.as_str())
            .collect::<Vec<_>>()
            .join(" + ");
        Edit::new(label, move |src| {
            edits.iter().fold(src.to_string(), |acc, e| e.apply(&acc))
        })
    }
}

fn line_ranges(src: &str) -> Vec<Range<usize>> {
    let mut out = Vec::new();
    let mut start = 0;
    for (i, b) in src.bytes().enumerate() {
        if b == b'\n' {
            out.push(start..i + 1);
            start = i + 1;
        }
    }
    if start < src.len() {
        out.push(start..src.len());
    }
    out
}

fn declared_name(line: &str) -> Option<&str> {
    let mut words = line.splitn(2, ' ');
    let kw = words.next()?;
    if !ITEM_KEYWORDS.contains(&kw) {
        return None;
    }
    let rest = words.next()?.trim_start();
    let end = rest
        .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_' || c == '.'))
        .unwrap_or(rest.len());
    Some(&rest[..end])
}

/// Byte range of the item declaring `name`: its header line up to the next column-0 line.
#[track_caller]
pub fn item_range(src: &str, name: &str) -> Range<usize> {
    let lines = line_ranges(src);
    let heads: Vec<usize> = lines
        .iter()
        .enumerate()
        .filter(|(_, r)| declared_name(&src[(*r).clone()]) == Some(name))
        .map(|(i, _)| i)
        .collect();
    assert!(
        heads.len() == 1,
        "HARNESS: item `{name}` is declared {} times",
        heads.len()
    );
    let first = heads[0];
    let mut last = first;
    for (i, r) in lines.iter().enumerate().skip(first + 1) {
        let text = &src[r.clone()];
        let column0 = !text.starts_with([' ', '\t', '\n', '\r']);
        if text.trim() == "}" && column0 {
            last = i;
            break;
        }
        if column0 && !text.trim().is_empty() {
            break;
        }
        last = i;
    }
    // Trailing blank lines belong to the gap, not the item.
    while last > first && src[lines[last].clone()].trim().is_empty() {
        last -= 1;
    }
    lines[first].start..lines[last].end
}

#[track_caller]
fn unique(hay: &str, needle: &str, scope: &str) -> usize {
    let hits: Vec<usize> = hay.match_indices(needle).map(|(i, _)| i).collect();
    assert!(
        hits.len() == 1,
        "HARNESS: `{needle}` matched {} times in {scope}",
        hits.len()
    );
    hits[0]
}

#[track_caller]
fn unique_line(src: &str, within: Range<usize>, containing: &str, scope: &str) -> Range<usize> {
    let hits: Vec<Range<usize>> = line_ranges(src)
        .into_iter()
        .filter(|r| r.start >= within.start && r.end <= within.end + 1)
        .filter(|r| src[r.clone()].contains(containing))
        .collect();
    assert!(
        hits.len() == 1,
        "HARNESS: line containing `{containing}` matched {} times in {scope}",
        hits.len()
    );
    hits[0].clone()
}

fn with_newline(line: &str) -> String {
    if line.ends_with('\n') {
        line.to_string()
    } else {
        format!("{line}\n")
    }
}

/// Replace the only occurrence of `from` anywhere in the file.
pub fn replace(from: &str, to: &str) -> Edit {
    let (from, to) = (from.to_string(), to.to_string());
    Edit::new(format!("replace `{from}`"), move |src| {
        let at = unique(src, &from, "the file");
        format!("{}{}{}", &src[..at], to, &src[at + from.len()..])
    })
}

/// Replace the only occurrence of `from` inside item `item`.
pub fn replace_in(item: &str, from: &str, to: &str) -> Edit {
    let (item, from, to) = (item.to_string(), from.to_string(), to.to_string());
    Edit::new(format!("in `{item}` replace `{from}`"), move |src| {
        let r = item_range(src, &item);
        let at = r.start + unique(&src[r.clone()], &from, &format!("item `{item}`"));
        format!("{}{}{}", &src[..at], to, &src[at + from.len()..])
    })
}

/// Delete the only line of item `item` that contains `containing`.
pub fn delete_line(item: &str, containing: &str) -> Edit {
    let (item, containing) = (item.to_string(), containing.to_string());
    Edit::new(format!("in `{item}` delete `{containing}`"), move |src| {
        let r = item_range(src, &item);
        let line = unique_line(src, r, &containing, &format!("item `{item}`"));
        format!("{}{}", &src[..line.start], &src[line.end..])
    })
}

/// Insert `new_line` (written with its own indentation) after the only matching line of `item`.
pub fn insert_after(item: &str, containing: &str, new_line: &str) -> Edit {
    let (item, containing, new_line) = (
        item.to_string(),
        containing.to_string(),
        new_line.to_string(),
    );
    Edit::new(format!("in `{item}` insert `{new_line}`"), move |src| {
        let r = item_range(src, &item);
        let line = unique_line(src, r, &containing, &format!("item `{item}`"));
        let head = with_newline(&src[..line.end]);
        format!("{head}{}{}", with_newline(&new_line), &src[line.end..])
    })
}

/// Swap two distinct lines of item `item`.
pub fn swap_lines(item: &str, a: &str, b: &str) -> Edit {
    let (item, a, b) = (item.to_string(), a.to_string(), b.to_string());
    Edit::new(format!("in `{item}` swap `{a}` and `{b}`"), move |src| {
        let r = item_range(src, &item);
        let scope = format!("item `{item}`");
        let la = unique_line(src, r.clone(), &a, &scope);
        let lb = unique_line(src, r, &b, &scope);
        assert!(la != lb, "HARNESS: swap targets are the same line");
        let (first, second) = if la.start < lb.start {
            (la, lb)
        } else {
            (lb, la)
        };
        format!(
            "{}{}{}{}{}",
            &src[..first.start],
            with_newline(&src[second.clone()]),
            &src[first.end..second.start],
            with_newline(&src[first.clone()]),
            &src[second.end..]
        )
    })
}

/// Move the line containing `line` so that it sits immediately before the line containing `before`.
pub fn move_line_before(item: &str, line: &str, before: &str) -> Edit {
    let (item, line, before) = (item.to_string(), line.to_string(), before.to_string());
    Edit::new(
        format!("in `{item}` move `{line}` before `{before}`"),
        move |src| {
            let r = item_range(src, &item);
            let scope = format!("item `{item}`");
            let moved = unique_line(src, r.clone(), &line, &scope);
            let target = unique_line(src, r, &before, &scope);
            let text = with_newline(&src[moved.clone()]);
            let without = format!("{}{}", &src[..moved.start], &src[moved.end..]);
            let at = if target.start > moved.start {
                target.start - (moved.end - moved.start)
            } else {
                target.start
            };
            format!("{}{}{}", &without[..at], text, &without[at..])
        },
    )
}

/// Append a block at the end of the file, separated by a blank line.
pub fn append(block: &str) -> Edit {
    let block = block.to_string();
    Edit::new("append block", move |src| {
        format!("{}\n{}", with_newline(src), with_newline(&block))
    })
}

/// Remove item `name` entirely.
pub fn delete_item(name: &str) -> Edit {
    let name = name.to_string();
    Edit::new(format!("delete item `{name}`"), move |src| {
        let r = item_range(src, &name);
        format!("{}{}", &src[..r.start], &src[r.end..])
    })
}

/// Move item `name` to the end of the file.
pub fn move_item_to_end(name: &str) -> Edit {
    let name = name.to_string();
    Edit::new(format!("move item `{name}` to the end"), move |src| {
        let r = item_range(src, &name);
        let item = with_newline(&src[r.clone()]);
        let rest = format!("{}{}", &src[..r.start], &src[r.end..]);
        format!("{}\n{item}", with_newline(rest.trim_end()))
    })
}

/// Delete every line whose trimmed text starts with `prefix`; at least one must exist.
pub fn delete_lines_starting(prefix: &str) -> Edit {
    let prefix = prefix.to_string();
    Edit::new(format!("delete lines starting `{prefix}`"), move |src| {
        let kept: String = src
            .split_inclusive('\n')
            .filter(|l| !l.trim_start().starts_with(prefix.as_str()))
            .collect();
        assert!(kept != src, "HARNESS: no line starts with `{prefix}`");
        kept
    })
}

/// Rename an identifier everywhere it appears as a whole word.
pub fn rename(old: &str, new: &str) -> Edit {
    let (old, new) = (old.to_string(), new.to_string());
    Edit::new(format!("rename `{old}` to `{new}`"), move |src| {
        let is_word = |c: char| c.is_ascii_alphanumeric() || c == '_';
        let mut out = String::with_capacity(src.len());
        let mut hits = 0;
        let mut i = 0;
        while i < src.len() {
            let rest = &src[i..];
            let before_ok = src[..i].chars().next_back().is_none_or(|c| !is_word(c));
            if before_ok && rest.starts_with(old.as_str()) {
                let after_ok = rest[old.len()..].chars().next().is_none_or(|c| !is_word(c));
                if after_ok {
                    out.push_str(&new);
                    i += old.len();
                    hits += 1;
                    continue;
                }
            }
            let c = rest.chars().next().unwrap_or_default();
            out.push(c);
            i += c.len_utf8();
        }
        assert!(hits > 0, "HARNESS: identifier `{old}` does not occur");
        out
    })
}

fn table_columns(src: &str, r: &Range<usize>, table: &str) -> Vec<String> {
    let header = &src[r.start..src[r.clone()].find('\n').map_or(r.end, |i| r.start + i)];
    let open = header
        .find('(')
        .unwrap_or_else(|| panic!("HARNESS: table `{table}` has no header"));
    let close = header
        .rfind(')')
        .unwrap_or_else(|| panic!("HARNESS: table `{table}` header is unclosed"));
    header[open + 1..close]
        .split(',')
        .map(|c| c.trim().to_string())
        .collect()
}

/// Set one cell of a `table` row to the expression `value`.
pub fn set_cell(table: &str, row: &str, column: &str, value: &str) -> Edit {
    let (table, row, column, value) = (
        table.to_string(),
        row.to_string(),
        column.to_string(),
        value.to_string(),
    );
    Edit::new(
        format!("set {table}[{row}][{column}] = {value}"),
        move |src| {
            let r = item_range(src, &table);
            let cols = table_columns(src, &r, &table);
            let idx = cols
                .iter()
                .position(|c| *c == column)
                .unwrap_or_else(|| panic!("HARNESS: table `{table}` has no column `{column}`"));
            let marker = format!("| {row} ");
            let line = unique_line(src, r, &marker, &format!("table `{table}`"));
            let text = src[line.clone()].trim_end_matches('\n');
            let (head, cells) = text
                .split_once("=>")
                .unwrap_or_else(|| panic!("HARNESS: row `{row}` has no `=>`"));
            let mut cells: Vec<String> = cells.split(',').map(|c| c.trim().to_string()).collect();
            assert!(
                cells.len() == cols.len(),
                "HARNESS: row `{row}` arity differs from its header"
            );
            cells[idx] = value.clone();
            format!(
                "{}{}=> {}\n{}",
                &src[..line.start],
                head,
                cells.join(", "),
                &src[line.end..]
            )
        },
    )
}

/// Append a row to `table`.
pub fn add_row(table: &str, label: &str, cells: &[String]) -> Edit {
    let (table, label, cells) = (table.to_string(), label.to_string(), cells.to_vec());
    Edit::new(format!("add row `{label}` to `{table}`"), move |src| {
        let r = item_range(src, &table);
        let cols = table_columns(src, &r, &table);
        assert!(
            cells.len() == cols.len(),
            "HARNESS: new row `{label}` has the wrong arity"
        );
        let row = format!("  | {label} => {}\n", cells.join(", "));
        let head = with_newline(&src[..r.end]);
        format!("{head}{row}{}", &src[r.end..])
    })
}

/// Reverse the order of the rows of `table`.
pub fn reverse_rows(table: &str) -> Edit {
    let table = table.to_string();
    Edit::new(format!("reverse rows of `{table}`"), move |src| {
        let r = item_range(src, &table);
        let block = &src[r.clone()];
        let lines: Vec<&str> = block.split_inclusive('\n').collect();
        let (rows, rest): (Vec<&str>, Vec<&str>) =
            lines.iter().partition(|l| l.trim_start().starts_with('|'));
        assert!(
            rows.len() > 1,
            "HARNESS: table `{table}` has fewer than two rows"
        );
        let mut rows: Vec<String> = rows.iter().map(|l| with_newline(l)).collect();
        rows.reverse();
        let rebuilt = format!("{}{}", rest.concat(), rows.concat());
        let rebuilt = if block.ends_with('\n') {
            rebuilt
        } else {
            rebuilt.trim_end_matches('\n').to_string()
        };
        format!("{}{}{}", &src[..r.start], rebuilt, &src[r.end..])
    })
}
