pub mod ast;
pub mod diag;
pub mod elab;
pub mod lexer;
pub mod parser;
pub mod span;

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use thiserror::Error;

pub use elab::{ElaboratedFinding, ElaboratedModule, elaborate_module};

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SyntaxVariant {
    Clause,
    Pipeline,
    Record,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Span {
    pub line: usize,
    pub col: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ClauseLine {
    pub line: usize,
    pub keyword: String,
    pub body: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlumbModule {
    pub variant: SyntaxVariant,
    pub imports: Vec<String>,
    pub items: Vec<PlumbItem>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PlumbItem {
    pub span: Span,
    pub kind: String,
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub signature: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub body: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub where_clause: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub by_checker: Option<String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub clauses: Vec<ClauseLine>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub fields: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub pipeline: Vec<String>,
}

impl PlumbItem {
    pub fn kind_label(&self) -> &str {
        &self.kind
    }

    pub fn name(&self) -> &str {
        &self.name
    }
}

#[derive(Debug, Error)]
#[error("{line}:{col}  {message}")]
pub struct ParseError {
    pub line: usize,
    pub col: usize,
    pub message: String,
}

const CLAUSE_TOP_KEYWORDS: &[&str] = &[
    "import",
    "assumption",
    "artifact",
    "nuisance",
    "measurement",
    "inference",
    "theory",
    "bridge",
    "condition",
    "claim",
    "compare",
    "scope",
];

const PIPELINE_TOP_KEYWORDS: &[&str] = &[
    "import",
    "assumption",
    "observable",
    "measurement",
    "inference",
    "nuisance",
    "bias",
    "model",
    "bridge",
    "property",
    "condition",
    "correspondence",
    "comparison",
    "scope",
];

pub fn parse_plumb(source: &str, variant: SyntaxVariant) -> Result<PlumbModule, ParseError> {
    match variant {
        SyntaxVariant::Clause => parse_clause_style(source),
        SyntaxVariant::Pipeline => parse_pipeline_style(source),
        SyntaxVariant::Record => parse_record_style(source),
    }
}

fn strip_line_comment(line: &str) -> &str {
    match line.find("--") {
        Some(idx) => &line[..idx],
        None => line,
    }
}

struct RawClauseBlock {
    line: usize,
    header: String,
    body_lines: Vec<(usize, String)>,
}

fn parse_clause_style(source: &str) -> Result<PlumbModule, ParseError> {
    let mut imports = Vec::new();
    let mut raw_blocks: Vec<RawClauseBlock> = Vec::new();

    for (idx, raw_line) in source.lines().enumerate() {
        let line_no = idx + 1;
        let clean = strip_line_comment(raw_line);
        let trimmed = clean.trim();
        if trimmed.is_empty() {
            continue;
        }
        let first_word = trimmed.split_whitespace().next().unwrap_or("");
        let is_indented = clean.starts_with(' ') || clean.starts_with('\t');

        if !is_indented && first_word == "import" {
            let target = trimmed["import".len()..].trim();
            if target.is_empty() {
                return Err(ParseError {
                    line: line_no,
                    col: 1,
                    message: "import statement missing module path".to_string(),
                });
            }
            imports.push(target.to_string());
            continue;
        }

        if !is_indented && CLAUSE_TOP_KEYWORDS.contains(&first_word) {
            raw_blocks.push(RawClauseBlock {
                line: line_no,
                header: trimmed.to_string(),
                body_lines: Vec::new(),
            });
        } else if let Some(last) = raw_blocks.last_mut() {
            last.body_lines.push((line_no, trimmed.to_string()));
        } else {
            return Err(ParseError {
                line: line_no,
                col: 1,
                message: format!(
                    "expected top-level keyword ({}), found `{first_word}`",
                    CLAUSE_TOP_KEYWORDS.join(", ")
                ),
            });
        }
    }

    let mut items = Vec::with_capacity(raw_blocks.len());
    for block in raw_blocks {
        items.push(parse_single_clause_block(
            block.line,
            &block.header,
            &block.body_lines,
        )?);
    }

    Ok(PlumbModule {
        variant: SyntaxVariant::Clause,
        imports,
        items,
    })
}

fn parse_single_clause_block(
    line: usize,
    header: &str,
    body_lines: &[(usize, String)],
) -> Result<PlumbItem, ParseError> {
    let mut parts = header.splitn(2, char::is_whitespace);
    let kind = parts.next().unwrap_or("").to_string();
    let rest = parts.next().unwrap_or("").trim();
    if rest.is_empty() {
        return Err(ParseError {
            line,
            col: 1,
            message: format!("declaration `{kind}` is missing a name"),
        });
    }

    let (head_before_assign, inline_rhs) = match rest.split_once(":=") {
        Some((h, r)) => (h.trim(), Some(r.trim())),
        None => (rest, None),
    };

    let (name_part, signature) = match head_before_assign.split_once(':') {
        Some((n, sig)) => (n.trim(), Some(sig.trim().to_string())),
        None => (head_before_assign.trim(), None),
    };

    let name = name_part
        .split_whitespace()
        .next()
        .unwrap_or("")
        .to_string();
    if name.is_empty() {
        return Err(ParseError {
            line,
            col: 1,
            message: format!("declaration `{kind}` has an empty identifier"),
        });
    }

    let mut clauses = Vec::new();
    let mut by_checker = None;
    let mut body = inline_rhs.map(str::to_string);

    if let Some(rhs) = inline_rhs
        && let Some(after) = rhs.strip_prefix("by ")
    {
        by_checker = Some(after.trim().to_string());
    }

    for (cline, text) in body_lines {
        if let Some(after) = text.strip_prefix(":= by ") {
            by_checker = Some(after.trim().to_string());
            continue;
        }
        if let Some(after) = text.strip_prefix("by ") {
            by_checker = Some(after.trim().to_string());
            continue;
        }
        let (kw, cbody) = split_clause_line(text);
        clauses.push(ClauseLine {
            line: *cline,
            keyword: kw,
            body: cbody,
        });
    }

    if body.is_none() && !clauses.is_empty() {
        body = Some(
            clauses
                .iter()
                .map(|c| format!("{} {}", c.keyword, c.body))
                .collect::<Vec<_>>()
                .join(" ; "),
        );
    }

    Ok(PlumbItem {
        span: Span { line, col: 1 },
        kind,
        name,
        signature,
        body,
        where_clause: None,
        by_checker,
        clauses,
        fields: BTreeMap::new(),
        pipeline: Vec::new(),
    })
}

fn split_clause_line(text: &str) -> (String, String) {
    if let Some(rest) = text.strip_prefix("conditioned on ") {
        return ("conditioned_on".to_string(), rest.trim().to_string());
    }
    if let Some(rest) = text.strip_prefix("expect blocked by ") {
        return ("expect_blocked_by".to_string(), rest.trim().to_string());
    }
    if let Some(rest) = text.strip_prefix("valid when ") {
        return ("valid_when".to_string(), rest.trim().to_string());
    }
    if let Some(rest) = text.strip_prefix("calibrated by ") {
        return ("calibrated_by".to_string(), rest.trim().to_string());
    }
    if let Some(rest) = text.strip_prefix('|') {
        return ("arm".to_string(), rest.trim().to_string());
    }
    let mut parts = text.splitn(2, char::is_whitespace);
    let kw = parts.next().unwrap_or("").to_string();
    let rest = parts.next().unwrap_or("").trim().to_string();
    (kw, rest)
}

fn parse_pipeline_style(source: &str) -> Result<PlumbModule, ParseError> {
    let mut imports = Vec::new();
    let mut blocks: Vec<(usize, String)> = Vec::new();

    for (idx, raw_line) in source.lines().enumerate() {
        let line_no = idx + 1;
        let clean = strip_line_comment(raw_line);
        let trimmed = clean.trim();
        if trimmed.is_empty() {
            continue;
        }
        let first_word = trimmed.split_whitespace().next().unwrap_or("");
        let is_indented = clean.starts_with(' ') || clean.starts_with('\t');

        if !is_indented && first_word == "import" {
            imports.push(trimmed["import".len()..].trim().to_string());
            continue;
        }

        if !is_indented && PIPELINE_TOP_KEYWORDS.contains(&first_word) {
            blocks.push((line_no, trimmed.to_string()));
        } else if let Some(last) = blocks.last_mut() {
            last.1.push(' ');
            last.1.push_str(trimmed);
        } else {
            return Err(ParseError {
                line: line_no,
                col: 1,
                message: format!(
                    "expected declaration keyword ({}), found `{first_word}`",
                    PIPELINE_TOP_KEYWORDS.join(", ")
                ),
            });
        }
    }

    let mut items = Vec::with_capacity(blocks.len());
    for (line_no, text) in blocks {
        items.push(parse_single_pipeline_block(line_no, &text)?);
    }

    Ok(PlumbModule {
        variant: SyntaxVariant::Pipeline,
        imports,
        items,
    })
}

fn parse_single_pipeline_block(line: usize, text: &str) -> Result<PlumbItem, ParseError> {
    let mut parts = text.splitn(2, char::is_whitespace);
    let kind = parts.next().unwrap_or("").to_string();
    let rest = parts.next().unwrap_or("").trim();
    if rest.is_empty() {
        return Err(ParseError {
            line,
            col: 1,
            message: format!("declaration `{kind}` is missing a name"),
        });
    }

    let (head, rhs) = match rest.split_once(":=") {
        Some((h, r)) => (h.trim(), Some(r.trim())),
        None => (rest, None),
    };

    let (name_part, signature) = match head.split_once(':') {
        Some((n, t)) => (n.trim(), Some(t.trim().to_string())),
        None => (head.trim(), None),
    };

    let name = name_part
        .split_whitespace()
        .next()
        .unwrap_or("")
        .to_string();

    let mut body = None;
    let mut where_clause = None;
    let mut by_checker = None;
    let mut pipeline = Vec::new();

    if let Some(rhs_text) = rhs {
        let (before_by, by_part) = split_keyword_clause(rhs_text, " by ");
        if let Some(b) = by_part {
            by_checker = Some(b.trim().to_string());
        }
        let (expr_part, where_part) = split_keyword_clause(before_by, " where ");
        if let Some(w) = where_part {
            where_clause = Some(w.trim().to_string());
        }
        let expr_trimmed = expr_part.trim();
        if expr_trimmed.contains("|>") {
            pipeline = expr_trimmed
                .split("|>")
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
                .collect();
        }
        if !expr_trimmed.is_empty() {
            body = Some(expr_trimmed.to_string());
        }
    }

    Ok(PlumbItem {
        span: Span { line, col: 1 },
        kind,
        name,
        signature,
        body,
        where_clause,
        by_checker,
        clauses: Vec::new(),
        fields: BTreeMap::new(),
        pipeline,
    })
}

fn split_keyword_clause<'a>(input: &'a str, needle: &str) -> (&'a str, Option<&'a str>) {
    match input.rfind(needle) {
        Some(idx) => (&input[..idx], Some(&input[idx + needle.len()..])),
        None => (input, None),
    }
}

fn parse_record_style(source: &str) -> Result<PlumbModule, ParseError> {
    let mut items = Vec::new();
    let lines: Vec<&str> = source.lines().collect();
    let mut i = 0;

    while i < lines.len() {
        let line_no = i + 1;
        let clean = strip_line_comment(lines[i]).trim();
        if clean.is_empty() {
            i += 1;
            continue;
        }

        let mut acc = clean.to_string();
        let mut depth: i32 = brace_delta(clean);
        while depth > 0 {
            i += 1;
            if i >= lines.len() {
                return Err(ParseError {
                    line: line_no,
                    col: 1,
                    message: "unclosed `{` in record declaration".to_string(),
                });
            }
            let next_clean = strip_line_comment(lines[i]).trim();
            if !next_clean.is_empty() {
                acc.push(' ');
                acc.push_str(next_clean);
                depth += brace_delta(next_clean);
            }
        }
        i += 1;

        items.push(parse_single_record_block(line_no, &acc)?);
    }

    Ok(PlumbModule {
        variant: SyntaxVariant::Record,
        imports: Vec::new(),
        items,
    })
}

fn brace_delta(s: &str) -> i32 {
    let mut d = 0;
    for ch in s.chars() {
        if ch == '{' {
            d += 1;
        } else if ch == '}' {
            d -= 1;
        }
    }
    d
}

fn parse_single_record_block(line: usize, text: &str) -> Result<PlumbItem, ParseError> {
    let (lhs, rhs) = text.split_once('=').ok_or_else(|| ParseError {
        line,
        col: 1,
        message: "record declaration must have the form `name = Kind { field: value, ... }`"
            .to_string(),
    })?;
    let name = lhs.trim().to_string();
    let rhs = rhs.trim();
    let open = rhs.find('{').ok_or_else(|| ParseError {
        line,
        col: 1,
        message: format!("record `{name}` is missing `{{`"),
    })?;
    let close = rhs.rfind('}').ok_or_else(|| ParseError {
        line,
        col: 1,
        message: format!("record `{name}` is missing `}}`"),
    })?;
    let kind = rhs[..open].trim().to_string();
    let inner = rhs[open + 1..close].trim();

    let mut fields = BTreeMap::new();
    for entry in split_top_level_commas(inner) {
        let entry = entry.trim();
        if entry.is_empty() {
            continue;
        }
        let (k, v) = entry.split_once(':').ok_or_else(|| ParseError {
            line,
            col: 1,
            message: format!("expected `field: value` inside `{name}`, got `{entry}`"),
        })?;
        let key = k.trim().to_string();
        if fields.insert(key.clone(), v.trim().to_string()).is_some() {
            return Err(ParseError {
                line,
                col: 1,
                message: format!("duplicate field `{key}` in record `{name}`"),
            });
        }
    }

    let by_checker = fields.get("method").cloned();
    let where_clause = fields.get("domain").cloned();

    Ok(PlumbItem {
        span: Span { line, col: 1 },
        kind,
        name,
        signature: None,
        body: fields
            .get("goal")
            .cloned()
            .or_else(|| fields.get("value").cloned()),
        where_clause,
        by_checker,
        clauses: Vec::new(),
        fields,
        pipeline: Vec::new(),
    })
}

fn split_top_level_commas(s: &str) -> Vec<String> {
    let mut out = Vec::new();
    let mut cur = String::new();
    let mut paren = 0i32;
    let mut bracket = 0i32;
    let mut brace = 0i32;

    for ch in s.chars() {
        match ch {
            '(' => paren += 1,
            ')' => paren -= 1,
            '[' => bracket += 1,
            ']' => bracket -= 1,
            '{' => brace += 1,
            '}' => brace -= 1,
            ',' if paren == 0 && bracket == 0 && brace == 0 => {
                out.push(std::mem::take(&mut cur));
                continue;
            }
            _ => {}
        }
        cur.push(ch);
    }
    if !cur.trim().is_empty() {
        out.push(cur);
    }
    out
}
