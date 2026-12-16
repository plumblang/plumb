use super::layout::{self, Doc};
use super::{CMP_BP, POSTFIX_BP, binary_spec, cmp_spelling, unary_spec};
use crate::ast::*;
use crate::lexer::{Token, TokenKind, lex};
use crate::span::{SourceFile, Span, Spanned};

pub fn select_spelling(mode: SelectMode) -> &'static str {
    match mode {
        SelectMode::ModelCoordinate => "model coordinate",
        SelectMode::MaskCovariate => "mask covariate",
        SelectMode::Censor => "censor",
        SelectMode::TruncateObserved => "truncate observed",
        SelectMode::TruncateLatent => "truncate latent",
    }
}

pub(super) fn quantifier_spelling(prop: &Prop) -> &'static str {
    if matches!(prop, Prop::Forall { .. }) {
        "forall"
    } else {
        "exists"
    }
}

pub(super) fn verb_spelling(verb: Verb) -> &'static str {
    match verb {
        Verb::Supports => "supports",
        Verb::Conflicts => "conflicts",
    }
}

pub(super) fn method_arg_text(arg: &MethodArg) -> String {
    let text = match arg {
        MethodArg::Str(text) | MethodArg::LeanRefute(text) => quoted(&text.value),
        MethodArg::Lake {
            theorem,
            project,
            module,
            ..
        } => format!(
            "theorem {} from lake {} module {}",
            theorem.dotted(),
            quoted(&project.value),
            module.dotted()
        ),
    };
    if arg.is_refutation() {
        format!("refute {text}")
    } else {
        text
    }
}

pub fn quoted(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\t' => out.push_str("\\t"),
            _ => out.push(ch),
        }
    }
    out.push('"');
    out
}

fn unit_label(symbol: &Ident, signature: Option<&UnitSignature>) -> String {
    match signature {
        Some(s) => format!(
            "{} {}: {}",
            symbol.text,
            quoted(&s.name.value),
            unit_text(&s.dimension)
        ),
        None => symbol.text.clone(),
    }
}

pub(super) fn decimal_text(value: &Decimal) -> String {
    let digits = &value.digits;
    if value.exp10 == 0 {
        return digits.clone();
    }
    let point = digits.len() as i64 + i64::from(value.exp10);
    if (-4..=0).contains(&point) {
        format!("0.{}{digits}", "0".repeat((-point) as usize))
    } else if point > 0 && point < digits.len() as i64 {
        let (whole, fraction) = digits.split_at(point as usize);
        format!("{whole}.{fraction}")
    } else if (1..=16).contains(&point) {
        format!("{digits}{}", "0".repeat(point as usize - digits.len()))
    } else {
        let exponent = point - 1;
        if digits.len() > 1 {
            let (leading, rest) = digits.split_at(1);
            format!("{leading}.{rest}e{exponent}")
        } else {
            format!("{digits}e{exponent}")
        }
    }
}

pub(super) fn unit_text(unit: &UnitExpr) -> String {
    use std::fmt::Write as _;

    let mut out = String::new();
    for (index, (factor, power)) in unit.factors.iter().enumerate() {
        let mut exponent = i16::from(*power);
        if index > 0 {
            if exponent < 0 {
                out.push('/');
                exponent = -exponent;
            } else {
                out.push('*');
            }
        }
        out.push_str(&factor.text);
        if exponent != 1 {
            let _ = write!(out, "^{exponent}");
        }
    }
    out
}

pub fn format(module: &Module, file: &SourceFile) -> String {
    if module
        .items
        .iter()
        .any(|item| matches!(item.kind, ItemKind::Error))
    {
        return file.text.clone();
    }

    let lexed = lex(file);
    let mut formatter = Formatter {
        file,
        tokens: &lexed.tokens,
        comments: module.comments.iter().copied().peekable(),
        previous: None,
        attached: 0,
        output: String::new(),
    };
    if let Some(study) = &module.study {
        formatter.study(study);
    }
    for import in &module.imports {
        formatter.line(import.span, 0, false, |f| f.import(import));
    }
    let mut index = 0;
    let mut groups = module.groups.iter().peekable();
    while index < module.items.len() || groups.peek().is_some() {
        if let Some(group) = groups.next_if(|g| g.first == index) {
            let entries = &module.items[index..index + group.count];
            let header = format!("{} {{", group.header);
            formatter.header(group.span, entries.first().map(|i| i.span), |_| {
                header.into()
            });
            for item in entries {
                formatter.clause(item.span, |f| f.group_entry(item));
            }
            formatter.close_block(group.span, 0);
            index += group.count;
        } else {
            let item = &module.items[index];
            index += 1;
            let start = index;
            if matches!(item.kind, ItemKind::Theory { .. }) {
                while module
                    .items
                    .get(index)
                    .is_some_and(|it| matches!(it.kind, ItemKind::Predict { .. }))
                {
                    index += 1;
                }
            }
            formatter.item(item, &module.items[start..index]);
        }
    }
    formatter.trailing_comment(u32::MAX);
    while let Some(span) = formatter.comments.next() {
        formatter.comment(span, 0);
    }
    if !formatter.output.is_empty() {
        formatter.output.push('\n');
    }
    formatter.output
}

struct Formatter<'a> {
    file: &'a SourceFile,
    tokens: &'a [Token],
    comments: std::iter::Peekable<std::iter::Copied<std::slice::Iter<'a, Span>>>,
    previous: Option<Span>,
    attached: usize,
    output: String,
}

impl Formatter<'_> {
    fn line(
        &mut self,
        span: Span,
        indent: usize,
        section: bool,
        build: impl FnOnce(&mut Self) -> Doc,
    ) {
        self.trailing_comment(span.start);
        if section && !self.output.is_empty() {
            self.output.push('\n');
        }
        while let Some(comment) = self.comments.next_if(|comment| comment.start < span.start) {
            self.comment(comment, indent);
        }
        let doc = build(self);
        while let Some(comment) = self.comments.next_if(|comment| comment.start < span.end) {
            self.comment(comment, indent);
        }
        let text = layout::render(&doc, indent);
        self.push_line(indent, &text);
        self.previous = Some(span);
    }

    fn trailing_comment(&mut self, before: u32) {
        let Some(previous) = self.previous else {
            return;
        };
        let line = self.file.line_col(previous.end).0;
        if let Some(comment) = self.comments.next_if(|comment| {
            comment.start >= previous.end
                && comment.start < before
                && self.file.line_col(comment.start).0 == line
        }) {
            self.output.push(' ');
            self.output.push_str(self.file.slice(comment).trim_end());
        }
    }

    fn comment(&mut self, span: Span, indent: usize) {
        self.push_line(indent, self.file.slice(span).trim_end());
    }

    fn push_line(&mut self, indent: usize, text: &str) {
        if !self.output.is_empty() {
            self.output.push('\n');
        }
        self.output.push_str(&" ".repeat(indent));
        self.output.push_str(text);
    }

    fn header(
        &mut self,
        item: Span,
        first_child: Option<Span>,
        build: impl FnOnce(&mut Self) -> Doc,
    ) {
        let mut span = item;
        if let Some(child) = first_child {
            let at = self
                .tokens
                .partition_point(|token| token.span.start < child.start);
            if let Some(previous) = at.checked_sub(1).and_then(|index| self.tokens.get(index)) {
                span.end = previous.span.end;
            }
        }
        self.line(span, 0, true, build);
    }

    fn clause(&mut self, span: Span, build: impl FnOnce(&mut Self) -> Doc) {
        self.line(span, 2, false, build);
    }

    fn block_open(&self, span: Span) -> Span {
        let first = self.tokens.partition_point(|t| t.span.start < span.start);
        self.tokens[first..]
            .iter()
            .find(|t| t.kind == TokenKind::LBrace)
            .expect("parsed block")
            .span
    }

    fn close_block(&mut self, span: Span, indent: usize) {
        self.line(
            Span::new(span.file, span.end - 1, span.end),
            indent,
            false,
            |_| "}".into(),
        );
    }

    fn sep(&mut self, at: u32, flat: &'static str) -> Doc {
        let mut parts = Vec::new();
        while let Some(comment) = self.comments.next_if(|comment| comment.start < at) {
            self.attached += 1;
            let text = self.file.slice(comment).trim_end();
            if parts.is_empty() && self.follows_token(comment) {
                parts.push(format!(" {text}").into());
            } else {
                if parts.is_empty() {
                    parts.push(Doc::HardLine);
                }
                parts.push(text.into());
            }
            parts.push(Doc::HardLine);
        }
        if parts.is_empty() {
            Doc::Break(flat)
        } else {
            Doc::Concat(parts)
        }
    }

    fn closer(&self, after: u32) -> u32 {
        let at = self
            .tokens
            .partition_point(|token| token.span.start < after);
        self.tokens.get(at).map_or(after, |token| token.span.end)
    }

    fn follows_token(&self, comment: Span) -> bool {
        let at = self
            .tokens
            .partition_point(|token| token.span.start < comment.start);
        at.checked_sub(1).is_some_and(|index| {
            self.file.line_col(self.tokens[index].span.end).0 == self.file.line_col(comment.start).0
        })
    }

    fn group(&self, mark: usize, body: impl Into<Doc>) -> Doc {
        let body = body.into();
        let flat = if self.attached == mark {
            body.flat_text()
        } else {
            None
        };
        Doc::Group {
            flat,
            body: Box::new(body),
        }
    }

    fn laid(&mut self, flat: String, build: impl FnOnce(&mut Self) -> Vec<Doc>) -> Doc {
        let mark = self.attached;
        let body = Doc::Concat(build(self));
        if self.attached != mark {
            return Doc::Group {
                flat: None,
                body: Box::new(body),
            };
        }
        let spelled = body.flat_text();
        debug_assert_eq!(spelled.as_deref(), Some(flat.as_str()));
        if spelled.as_deref() != Some(flat.as_str()) {
            return flat.into();
        }
        Doc::Group {
            flat: Some(flat),
            body: Box::new(body),
        }
    }

    fn hanging<T>(
        &mut self,
        items: &[T],
        start: impl Fn(&T) -> u32,
        mut element: impl FnMut(&mut Self, &T) -> Doc,
    ) -> Doc {
        let Some((first, rest)) = items.split_first() else {
            return Doc::Text(String::new());
        };
        let mark = self.attached;
        let first = element(self, first);
        let mut tail = Vec::new();
        for item in rest {
            tail.push(",".into());
            tail.push(self.sep(start(item), " "));
            tail.push(element(self, item));
        }
        self.group(mark, vec![first, Doc::nest(tail)])
    }

    fn block<T>(
        &mut self,
        open: String,
        items: &[T],
        start: impl Fn(&T) -> u32,
        mut element: impl FnMut(&mut Self, &T) -> Doc,
        end: u32,
        close: &str,
    ) -> Doc {
        let mark = self.attached;
        let mut inner = Vec::new();
        for (index, item) in items.iter().enumerate() {
            if index > 0 {
                inner.push(",".into());
            }
            inner.push(self.sep(start(item), if index == 0 { "" } else { " " }));
            inner.push(element(self, item));
        }
        let close_slot = self.sep(end, "");
        self.group(
            mark,
            vec![open.into(), Doc::nest(inner), close_slot, close.into()],
        )
    }

    fn paths(&mut self, paths: &[Path]) -> Doc {
        self.hanging(
            paths,
            |path| path.span.start,
            |_, path| path.dotted().into(),
        )
    }

    fn exprs(&mut self, exprs: &[Expr]) -> Doc {
        self.hanging(exprs, |expr| expr.span.start, |f, expr| f.expr(expr, 0))
    }

    fn tail_paths(&mut self, parts: &mut Vec<Doc>, keyword: &str, paths: &[Path]) {
        if !paths.is_empty() {
            parts.push(format!(" {keyword} ").into());
            parts.push(self.paths(paths));
        }
    }

    fn statement(parts: &mut Vec<Doc>, statement: Option<&StrLit>) {
        if let Some(statement) = statement {
            parts.push(Doc::nest(vec![
                Doc::Break(" "),
                quoted(&statement.value).into(),
            ]));
        }
    }

    fn study(&mut self, study: &Study) {
        self.header(study.span, study.entries.first().map(|e| e.span), |_| {
            format!("study {} {{", study.name.text).into()
        });
        for entry in &study.entries {
            if let StudyEntry::Forecast(plan) = &entry.node {
                let open = self.block_open(entry.span);
                self.clause(
                    Span {
                        end: open.end,
                        ..entry.span
                    },
                    |_| {
                        format!(
                            "forecast {}{} against {} {{",
                            plan.role.dotted(),
                            plan.minus
                                .as_ref()
                                .map(|p| format!(" - {}", p.dotted()))
                                .unwrap_or_default(),
                            plan.scope.dotted()
                        )
                        .into()
                    },
                );
                for clause in &plan.clauses {
                    self.line(clause.span, 4, false, |_| {
                        forecast_text(&clause.node).into()
                    });
                }
                self.close_block(entry.span, 2);
                continue;
            }
            self.clause(entry.span, |f| {
                let (prefix, datasets) = match &entry.node {
                    StudyEntry::Forecast(_) => unreachable!(),
                    StudyEntry::Source { name, pin } => {
                        let mark = f.attached;
                        let tail =
                            Doc::nest(vec![f.sep(pin.span.start, " "), quoted(&pin.value).into()]);
                        return f
                            .group(mark, vec![format!("source {} pin", name.text).into(), tail]);
                    }
                    StudyEntry::Reviewed(key) => {
                        return format!("reviewed {}", key.dotted()).into();
                    }
                    StudyEntry::Datasets(datasets) => ("datasets".into(), datasets),
                    StudyEntry::Fit {
                        name,
                        source,
                        datasets,
                    } => (
                        format!("fit {} from {} uses", name.text, source.text),
                        datasets,
                    ),
                    StudyEntry::Identity { key, datasets } => {
                        (format!("identity {} =", key.dotted()), datasets)
                    }
                };
                f.block(
                    format!("{prefix} ["),
                    datasets,
                    |s| s.span.start,
                    |_, s| quoted(&s.value).into(),
                    entry.span.end,
                    "]",
                )
            });
        }
        self.close_block(study.span, 0);
    }

    fn import(&mut self, import: &Import) -> Doc {
        let mut flat = format!("import {}", import.path.dotted());
        let items = |item: &ImportItem| match &item.alias {
            Some(alias) => format!("{} as {}", item.name.text, alias.text),
            None => item.name.text.clone(),
        };
        if !import.items.is_empty() {
            flat.push_str(&format!(" ({})", join(import.items.iter().map(items))));
        }
        self.laid(flat, |f| {
            let mut parts = vec![format!("import {}", import.path.dotted()).into()];
            if !import.items.is_empty() {
                parts.push(" ".into());
                parts.push(f.block(
                    "(".into(),
                    &import.items,
                    |item| item.span.start,
                    |_, item| items(item).into(),
                    import.span.end,
                    ")",
                ));
            }
            parts
        })
    }

    fn group_entry(&mut self, item: &Item) -> Doc {
        let (head, unit, doc) = match &item.kind {
            ItemKind::Role {
                name,
                coordinates,
                ty,
                doc,
            } => {
                return self.role(
                    role_leaf(&name.dotted()),
                    coordinates,
                    ty,
                    doc.as_ref(),
                    item.span.end,
                );
            }
            ItemKind::Assumption {
                name, statement, ..
            } => (name.dotted(), None, statement.as_ref()),
            ItemKind::Unit {
                symbol,
                signature,
                scale,
                authority,
            } => (
                unit_label(symbol, signature.as_ref()),
                scale.as_ref(),
                Some(authority),
            ),
            _ => unreachable!(),
        };
        self.declaration(head, unit, doc)
    }

    fn declaration(&mut self, head: String, unit: Option<&Expr>, doc: Option<&StrLit>) -> Doc {
        let mut flat = head.clone();
        if let Some(scale) = unit {
            flat.push_str(&format!(" = {}", expr_text(scale, 0)));
        }
        if let Some(doc) = doc {
            append_phrase(&mut flat, &quoted(&doc.value));
        }
        self.laid(flat, |f| {
            let mut parts = vec![match unit {
                Some(scale) => vec![format!("{head} = ").into(), f.expr(scale, 0)].into(),
                None => head.into(),
            }];
            Self::statement(&mut parts, doc);
            parts
        })
    }

    fn coordinates(&mut self, coordinates: &[Coordinate], end: u32) -> Doc {
        self.block(
            "(".into(),
            coordinates,
            |c| c.name.span.start,
            |_, c| coordinate_text(c).into(),
            end,
            ")",
        )
    }

    fn role(
        &mut self,
        name: &str,
        coordinates: &[Coordinate],
        ty: &Type,
        doc: Option<&StrLit>,
        end: u32,
    ) -> Doc {
        let suffix = typed_label("", ty);
        let mut text = format!("{name}{}{suffix}", coordinates_text(coordinates));
        if let Some(doc) = doc {
            append_phrase(&mut text, &quoted(&doc.value));
        }
        self.laid(text, |f| {
            let mut parts = vec![name.to_string().into()];
            if !coordinates.is_empty() {
                parts.push(f.coordinates(coordinates, end));
            }
            parts.push(suffix.into());
            Self::statement(&mut parts, doc);
            parts
        })
    }

    fn item(&mut self, item: &Item, predictions: &[Item]) {
        let span = item.span;
        match &item.kind {
            ItemKind::Assumption {
                name,
                kind,
                statement,
                states,
            } => {
                let head = format!("assumption {}: {}", name.dotted(), kind.node.label());
                let mut text = head.clone();
                if let Some(statement) = statement {
                    append_phrase(&mut text, &quoted(&statement.value));
                }
                self.header(span, None, |f| {
                    f.laid(text, |_| {
                        let mut parts = vec![head.into()];
                        Self::statement(&mut parts, statement.as_ref());
                        parts
                    })
                });
                if let Some(states) = states {
                    self.clause(span, |f| {
                        f.laid(format!("states {}", prop_text(states)), |f| {
                            vec!["states ".into(), f.prop(states)]
                        })
                    });
                }
            }
            ItemKind::Catalogue { name, statement } => self.header(span, None, |f| {
                f.laid(
                    format!("catalogue {}: {}", name.text, quoted(&statement.value)),
                    |_| {
                        let mut parts = vec![format!("catalogue {}:", name.text).into()];
                        Self::statement(&mut parts, Some(statement));
                        parts
                    },
                )
            }),
            ItemKind::Release {
                name,
                statement,
                objects,
                covariance,
            } => {
                self.header(span, None, |f| {
                    f.laid(
                        format!("release {}: {}", name.text, quoted(&statement.value)),
                        |_| {
                            let mut parts = vec![format!("release {}:", name.text).into()];
                            Self::statement(&mut parts, Some(statement));
                            parts
                        },
                    )
                });
                for (key, path) in [("objects", objects), ("covariance", covariance)] {
                    if let Some(path) = path {
                        let text = format!("{key} {}", path.dotted());
                        self.clause(path.span, |_| text.into());
                    }
                }
            }
            ItemKind::Artifact { name, ty, pins } => {
                let header = format!("artifact {}: {}", name.text, type_text(ty));
                self.header(span, pins.first().map(|pin| pin.span), |_| header.into());
                for pin in pins {
                    self.clause(pin.span, |f| f.pin(&pin.node, pin.span.end));
                }
            }
            ItemKind::Table {
                name,
                columns,
                rows,
            } => {
                let header = format!("table {}({})", name.text, idents_text(columns));
                self.header(span, rows.first().map(|row| row.span), |_| header.into());
                for row in rows {
                    self.clause(row.span, |f| {
                        f.laid(
                            format!("| {} => {}", row.label.text, exprs_text(&row.cells)),
                            |f| {
                                vec![
                                    format!("| {} => ", row.label.text).into(),
                                    f.exprs(&row.cells),
                                ]
                            },
                        )
                    });
                }
            }
            ItemKind::Nuisance {
                name,
                ty,
                prior,
                assuming,
            } => {
                let head = format!("nuisance {}: {} ~ ", name.text, type_text(ty));
                let mut text = format!("{head}{}", expr_text(prior, 0));
                append_paths(&mut text, "assuming", assuming);
                self.header(span, None, |f| {
                    f.laid(text, |f| {
                        let mut parts = vec![head.into(), f.expr(prior, 0)];
                        f.tail_paths(&mut parts, "assuming", assuming);
                        parts
                    })
                });
            }
            ItemKind::Convention {
                name,
                ty,
                value,
                authority,
            } => {
                let head = format!("convention {}: {} = ", name.text, type_text(ty));
                let mut text = format!("{head}{}", expr_text(value, 0));
                if let Some(authority) = authority {
                    append_phrase(&mut text, &quoted(&authority.value));
                }
                self.header(span, None, |f| {
                    f.laid(text, |f| {
                        let mut parts = vec![head.into(), f.expr(value, 0)];
                        Self::statement(&mut parts, authority.as_ref());
                        parts
                    })
                });
            }
            ItemKind::Unit {
                symbol,
                signature,
                scale,
                authority,
            } => {
                let head = format!("unit {}", unit_label(symbol, signature.as_ref()));
                self.header(span, None, |f| {
                    f.declaration(head, scale.as_ref(), Some(authority))
                });
            }
            ItemKind::Bounded {
                name,
                bound,
                assuming,
            } => {
                let mut text = format!("bounded {}: {}", name.text, expr_text(bound, 0));
                append_paths(&mut text, "assuming", assuming);
                self.header(span, None, |f| {
                    f.laid(text, |f| {
                        let mut parts =
                            vec![format!("bounded {}: ", name.text).into(), f.expr(bound, 0)];
                        f.tail_paths(&mut parts, "assuming", assuming);
                        parts
                    })
                });
            }
            ItemKind::Observable {
                layer,
                name,
                ty,
                stages,
                reading,
            } => {
                let head = format!(
                    "{} {}: {}",
                    layer.keyword(),
                    name.text,
                    observable_type_text(ty)
                );
                let mut text = head.clone();
                let tail = if let Some(reading) = reading {
                    text.push_str(&format!(
                        " = {} +- {}",
                        expr_text(&reading.center, 0),
                        expr_text(&reading.sigma, 0)
                    ));
                    if let Some(unit) = &reading.unit {
                        append_phrase(&mut text, &unit_text(unit));
                    }
                    &stages[2..]
                } else {
                    stages.as_slice()
                };
                let braced = reading.is_none()
                    || !matches!(
                        tail,
                        [] | [Spanned {
                            node: Stage::Assuming(_),
                            ..
                        }]
                    );
                if braced {
                    text.push_str(" {");
                }
                self.header(span, tail.first().map(|s| s.span), |f| {
                    f.laid(text, |f| {
                        let mut parts = vec![head.into()];
                        if let Some(reading) = reading {
                            parts.push(" = ".into());
                            parts.push(f.expr(&reading.center, 0));
                            parts.push(" +- ".into());
                            parts.push(f.expr(&reading.sigma, 0));
                            if let Some(unit) = &reading.unit {
                                parts.push(format!(" {}", unit_text(unit)).into());
                            }
                        }
                        if braced {
                            parts.push(" {".into());
                        }
                        parts
                    })
                });
                for stage in tail {
                    self.clause(stage.span, |f| f.stage(&stage.node));
                }
                if braced {
                    self.close_block(span, 0);
                }
            }
            ItemKind::Role {
                name,
                coordinates,
                ty,
                doc,
            } => {
                self.header(span, None, |f| {
                    f.role(
                        &format!("role {}", name.dotted()),
                        coordinates,
                        ty,
                        doc.as_ref(),
                        span.end,
                    )
                });
            }
            ItemKind::AssumptionBundle { name, assumptions } => self.header(span, None, |f| {
                f.laid(
                    format!(
                        "assumptions {} = {}",
                        name.dotted(),
                        paths_text(assumptions)
                    ),
                    |f| {
                        vec![
                            format!("assumptions {} = ", name.dotted()).into(),
                            f.paths(assumptions),
                        ]
                    },
                )
            }),
            ItemKind::Mixin {
                name,
                members,
                predictions,
            } => {
                self.theory_body(span, format!("mixin {}", name.text), members, predictions);
            }
            ItemKind::Theory {
                name,
                extends,
                members,
            } => {
                let mut header = format!("theory {}", name.text);
                if let Some(parent) = extends {
                    append_phrase(&mut header, "extends");
                    append_phrase(&mut header, &parent.dotted());
                }
                self.theory_body(span, header, members, predictions);
            }
            ItemKind::Def(def) => self.header(span, None, |f| f.def(def, "")),
            ItemKind::Predict { .. } => unreachable!("predictions belong to a theory"),
            ItemKind::Fit(fit) => {
                let mut model = fit.model.dotted();
                if fit.linear {
                    model = format!("linear({model})");
                }
                if let Some(offset) = &fit.offset {
                    model.push_str(&format!(" + {}", expr_text(offset, 0)));
                }
                if let Some(b) = &fit.binder {
                    model.push_str(&format!(" as {}", b.text));
                }
                let mut clauses: Vec<_> = fit
                    .clauses
                    .iter()
                    .map(|c| (c.span, Some(&c.node), None))
                    .chain(fit.judges.iter().map(|j| (j.span, None, Some(&j.node))))
                    .collect();
                clauses.sort_by_key(|(span, ..)| span.start);
                let header = format!(
                    "fit {}: {} ~ {model}",
                    fit.name.text,
                    paths_text(&fit.observed)
                );
                self.header(
                    span,
                    Some(clauses.first().map_or(fit.method.span, |c| c.0)),
                    |_| header.into(),
                );
                for (at, clause, judge) in clauses {
                    self.clause(at, |f| match (clause, judge) {
                        (Some(clause), _) => f.fit_clause(clause),
                        (_, Some(judge)) => f.judge(judge),
                        _ => unreachable!(),
                    });
                }
                let method = format!("by {}", fit.method.name.text);
                self.clause(fit.method.span, |_| method.into());
            }
            ItemKind::Correlated {
                name,
                pair,
                cov,
                assuming,
            } => {
                let head = format!("correlated {}: {} cov ", name.text, paths_text(pair));
                let mut text = format!("{head}{}", expr_text(cov, 0));
                if !assuming.is_empty() {
                    text.push_str(&format!(" assuming {}", paths_text(assuming)));
                }
                self.header(span, None, |f| {
                    f.laid(text, |f| {
                        let mut parts = vec![head.into(), f.expr(cov, 0)];
                        f.tail_paths(&mut parts, "assuming", assuming);
                        parts
                    })
                });
            }
            ItemKind::Rule {
                name,
                inputs,
                targets,
                requires,
                grants,
                valid_when,
                arms,
            } => {
                let text = format!(
                    "rule {}: ({}) -> {}",
                    name.text,
                    paths_text(inputs),
                    paths_text(targets)
                );
                let header = |f: &mut Self| {
                    f.laid(text, |f| {
                        vec![
                            format!("rule {}: ", name.text).into(),
                            f.block(
                                "(".into(),
                                inputs,
                                |path| path.span.start,
                                |_, path| path.dotted().into(),
                                targets[0].span.start,
                                ")",
                            ),
                            " -> ".into(),
                            f.paths(targets),
                        ]
                    })
                };
                self.mapping(span, header, targets, (requires, grants), valid_when, arms);
            }
            ItemKind::Condition { name, params, body } => {
                self.header(span, None, |f| {
                    let head = format!("condition {}{} =", name.text, params_text(params));
                    f.laid(format!("{head} {}", prop_text(body)), |f| {
                        vec![head.into(), Doc::nest(vec![Doc::Break(" "), f.prop(body)])]
                    })
                });
            }
            ItemKind::Claim {
                name,
                goal,
                discharges,
                judges,
                method,
            } => {
                let Some(goal) = goal else {
                    let text = format!("claim {} discharges {}", name.text, paths_text(discharges));
                    self.obligation(span, |_| text.into(), judges, method.as_ref());
                    return;
                };
                let head = format!("claim {}: ", name.text);
                let text = format!("{head}{}", goal_text(goal));
                let header = |f: &mut Self| {
                    f.laid(text, |f| {
                        let mut parts = vec![head.into()];
                        match goal {
                            Goal::Prop(prop) => parts.push(f.prop(prop)),
                            Goal::Relation {
                                subject,
                                verb,
                                condition,
                            } => {
                                parts.push(f.expr(subject, 0));
                                parts.push(format!(" {} ", verb_spelling(*verb)).into());
                                parts.push(f.expr(condition, 0));
                            }
                        }
                        parts
                    })
                };
                if let (Some(first), Some(last)) = (discharges.first(), discharges.last()) {
                    let keyword = self
                        .tokens
                        .partition_point(|token| token.span.start < first.span.start)
                        - 1;
                    let clause =
                        Span::new(span.file, self.tokens[keyword].span.start, last.span.end);
                    let split = judges.partition_point(|judge| judge.span.start < clause.start);
                    let child = if split > 0 { judges[0].span } else { clause };
                    self.header(span, Some(child), header);
                    for judge in &judges[..split] {
                        self.clause(judge.span, |f| f.judge(&judge.node));
                    }
                    self.clause(clause, |f| {
                        f.laid(format!("discharges {}", paths_text(discharges)), |f| {
                            vec!["discharges ".into(), f.paths(discharges)]
                        })
                    });
                    self.clauses(&judges[split..], method.as_ref());
                } else {
                    self.obligation(span, header, judges, method.as_ref());
                }
            }
            ItemKind::Compare {
                name,
                observed,
                model,
                judges,
                method,
            } => {
                let text = format!(
                    "compare {}: {} ~ {}",
                    name.text,
                    paths_text(observed),
                    expr_text(model, 0)
                );
                self.obligation(
                    span,
                    |f| {
                        f.laid(text, |f| {
                            vec![
                                format!("compare {}: ", name.text).into(),
                                f.paths(observed),
                                " ~ ".into(),
                                f.expr(model, 0),
                            ]
                        })
                    },
                    judges,
                    method.as_ref(),
                );
            }
            ItemKind::Scope { name, entries } => {
                let header = format!("scope {} {{", name.dotted());
                self.header(span, entries.first().map(|entry| entry.span), |_| {
                    header.into()
                });
                for entry in entries {
                    self.clause(entry.span, |f| f.scope_entry(&entry.node));
                }
                self.close_block(span, 0);
            }
            ItemKind::Audit {
                theory,
                scope,
                experiment,
            } => {
                let name = experiment
                    .as_ref()
                    .map_or_else(String::new, |e| format!("{}: ", e.name.text));
                let clauses = experiment
                    .as_ref()
                    .map_or(&[][..], |e| e.clauses.as_slice());
                let body = if clauses.is_empty() { "" } else { " {" };
                let text = format!(
                    "audit {name}{} against {}{body}",
                    theory.dotted(),
                    scope.dotted()
                );
                self.header(span, clauses.first().map(|c| c.span), |_| text.into());
                for clause in clauses {
                    self.clause(clause.span, |f| match &clause.node {
                        ExperimentClause::Free(id) => format!("free {}", id.text).into(),
                        ExperimentClause::Published(id) => {
                            format!("published fit {}", id.text).into()
                        }
                        ExperimentClause::Fix(id, expr) => {
                            let mark = f.attached;
                            let arg = f.expr(expr, 0);
                            f.group(mark, vec![format!("fix {} = ", id.text).into(), arg])
                        }
                        ExperimentClause::Witness { path, sha256 } => {
                            let mark = f.attached;
                            let sep = f.sep(sha256.span.start, " ");
                            f.group(
                                mark,
                                vec![
                                    format!("witness from {} sha256", quoted(&path.value)).into(),
                                    Doc::nest(vec![sep, quoted(&sha256.value).into()]),
                                ],
                            )
                        }
                    });
                }
                if !clauses.is_empty() {
                    self.close_block(span, 0);
                }
            }
            ItemKind::Error => {}
        }
    }

    fn pin(&mut self, pin: &Pin, end: u32) -> Doc {
        let text = match pin {
            Pin::Producer(file) | Pin::Input(file) => {
                let kind = if matches!(pin, Pin::Producer(_)) {
                    "producer"
                } else {
                    "input"
                };
                let from = if file.supplied { " from" } else { "" };
                let head = format!("{kind}{from} {} sha256", quoted(&file.path));
                let hash = quoted(&file.sha256);
                return self.laid(format!("{head} {hash}"), |_| {
                    vec![head.into(), Doc::nest(vec![Doc::Break(" "), hash.into()])]
                });
            }
            Pin::Delimiter(s) => format!("delimiter {}", quoted(&s.value)),
            Pin::Objects(s) => format!("objects {}", quoted(&s.value)),
            Pin::Hdu(HduPin::Index(index)) => format!("hdu {index}"),
            Pin::Hdu(HduPin::Name(s)) => format!("hdu {}", quoted(&s.value)),
            Pin::Labels(v) => format!(
                "labels {}",
                v.iter()
                    .map(|s| quoted(&s.value))
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Pin::Layout(l) => format!("layout {}", l.text),
            Pin::From(path) => format!("from {}", quoted(&path.value)),
            Pin::Release(path) => format!("release {}", path.dotted()),
            Pin::Axes(path) => format!("axes {}", paths_text(path)),
            Pin::Coordinates(coords) => format!("coordinates {}", coordinates_text(coords)),
            Pin::Rows(count) => format!("rows {count}"),
            Pin::Includes(paths) => format!("includes {}", paths_text(paths)),
        };
        self.laid(text.clone(), |f| match pin {
            Pin::Labels(labels) => vec![
                "labels ".into(),
                f.hanging(labels, |s| s.span.start, |_, s| quoted(&s.value).into()),
            ],
            Pin::Axes(paths) => vec!["axes ".into(), f.paths(paths)],
            Pin::Coordinates(coords) => vec!["coordinates ".into(), f.coordinates(coords, end)],
            Pin::Includes(paths) => vec!["includes ".into(), f.paths(paths)],
            _ => vec![text.into()],
        })
    }

    fn theory_body(
        &mut self,
        span: Span,
        mut header: String,
        members: &[Spanned<Member>],
        predictions: &[Item],
    ) {
        header.push_str(" {");
        let mut predictions = predictions.iter().peekable();
        let mut members = members.iter().peekable();
        let first = members
            .peek()
            .map(|m| m.span)
            .into_iter()
            .chain(predictions.peek().map(|p| p.span))
            .min();
        self.header(span, first, |_| header.into());
        while members.peek().is_some() || predictions.peek().is_some() {
            if let Some(member) = members.next_if(|m| {
                predictions
                    .peek()
                    .is_none_or(|p| m.span.start < p.span.start)
            }) {
                self.clause(member.span, |f| f.member(&member.node));
            } else if let Some(prediction) = predictions.next() {
                self.prediction(prediction);
            }
        }
        self.close_block(span, 0);
    }

    fn member(&mut self, member: &Member) -> Doc {
        match member {
            Member::Param {
                param: p,
                is_override,
            } => {
                let prefix = if *is_override {
                    "override param "
                } else {
                    "param "
                };
                self.laid(format!("{prefix}{}", param_text(p)), |f| {
                    vec![prefix.into(), f.param(p)]
                })
            }
            Member::Assume(paths) | Member::Relax(paths) => {
                let keyword = if matches!(member, Member::Assume(_)) {
                    "assume"
                } else {
                    "relax"
                };
                self.laid(format!("{keyword} {}", paths_text(paths)), |f| {
                    vec![format!("{keyword} ").into(), f.paths(paths)]
                })
            }
            Member::Include(path) => format!("include {}", path.dotted()).into(),
            Member::Where(expr) => self.laid(format!("where {}", expr_text(expr, 0)), |f| {
                vec!["where ".into(), f.expr(expr, 0)]
            }),
            Member::Def { def, is_override } => {
                self.def(def, if *is_override { "override " } else { "" })
            }
        }
    }

    fn param(&mut self, param: &Param) -> Doc {
        if let Some((lo, hi)) = &param.bounds
            && let Type::Unit(unit) = &param.ty
            && bound_magnitude(lo, unit).is_some()
            && bound_magnitude(hi, unit).is_some()
        {
            return param_text(param).into();
        }
        let Some(call) = &param.backend else {
            return param_text(param).into();
        };
        let name = match &param.axis {
            Some(axis) => format!(
                "{}({} in {})",
                param.name.text,
                axis.var.text,
                expr_text(&axis.range, 0)
            ),
            None => param.name.text.clone(),
        };
        let mut parts = vec![
            format!("{} from ", typed_label(&name, &param.ty)).into(),
            self.expr(call, 0),
        ];
        if let Some((lo, hi)) = &param.bounds {
            parts.push(format!(" in [{}, {}]", expr_text(lo, 0), expr_text(hi, 0)).into());
        }
        parts.into()
    }

    fn def(&mut self, def: &Def, prefix: &str) -> Doc {
        let mut head = format!("{prefix}def {}{}", def.name.text, params_text(&def.params));
        if let Some(ty) = &def.ty {
            head.push_str(": ");
            head.push_str(&type_text(ty));
        }
        self.laid(format!("{prefix}{}", def_text(def)), |f| {
            let mut parts = vec![head.into()];
            if let Some(guard) = &def.guard {
                parts.push(" when ".into());
                parts.push(f.expr(guard, 0));
            }
            parts.push(" =".into());
            let slot = f.sep(def.body.span.start, " ");
            parts.push(Doc::nest(vec![slot, f.expr(&def.body, 0)]));
            if let Some(fixed) = &def.fixed {
                parts.push(Doc::nest(vec![
                    f.sep(fixed.source.span.start, " "),
                    format!("fixed from {}", fixed.source.dotted()).into(),
                    f.sep(fixed.premise.span.start, " "),
                    format!("assuming {}", fixed.premise.dotted()).into(),
                ]));
            }
            parts
        })
    }

    fn arm(&mut self, arm: &Arm, prefix: &str) -> Doc {
        let mut head = format!("{prefix}{}", arm.label.dotted());
        if !arm.binders.is_empty() {
            head.push_str(&format!("({})", idents_text(&arm.binders)));
        }
        self.laid(format!("{prefix}{}", arm_text(arm)), |f| {
            let slot = f.sep(arm.body.span.start, " ");
            let mut body = vec![slot, f.expr(&arm.body, 0)];
            for shift in &arm.shared {
                let mark = f.attached;
                let shared_slot = f.sep(shift.systematic.span.start, " ");
                let along = f.expr(&shift.along, 0);
                body.push(shared_slot);
                body.push(f.group(
                    mark,
                    vec![
                        format!("shared {} along ", shift.systematic.dotted()).into(),
                        along,
                    ],
                ));
            }
            vec![format!("{head} =").into(), Doc::nest(body)]
        })
    }

    fn prediction(&mut self, item: &Item) {
        let ItemKind::Predict {
            is_override,
            name,
            theory,
            arms,
            grants,
            ..
        } = &item.kind
        else {
            unreachable!()
        };
        let keyword = if *is_override {
            "override predict"
        } else {
            "predict"
        };
        let id = &name.text[theory.dotted().len() + 1..];
        if let [arm] = arms.as_slice()
            && !self.file.slice(item.span).ends_with('}')
            && id == arm.label.dotted()
        {
            self.clause(
                Span::new(item.span.file, item.span.start, arm.span.end),
                |f| f.arm(arm, &format!("{keyword} ")),
            );
            if let Some(g) = grants {
                self.line(g.span, 4, false, |f| {
                    f.laid(format!("assuming {}", paths_text(&g.node)), |f| {
                        vec!["assuming ".into(), f.paths(&g.node)]
                    })
                });
            }
        } else {
            let head: String = if name.span == arms[0].label.span {
                keyword.into()
            } else {
                format!("{keyword} {id}")
            };
            let mut text = head.clone();
            if let Some(g) = grants {
                append_paths(&mut text, "assuming", &g.node);
            }
            text.push_str(" {");
            let open = self.block_open(item.span);
            self.line(
                Span::new(item.span.file, item.span.start, open.end),
                2,
                false,
                |f| {
                    f.laid(text, |f| {
                        let mut parts = vec![head.into()];
                        if let Some(g) = grants {
                            f.tail_paths(&mut parts, "assuming", &g.node);
                        }
                        parts.push(" {".into());
                        parts
                    })
                },
            );
            for arm in arms {
                self.line(arm.span, 4, false, |f| f.arm(arm, ""));
            }
            self.close_block(item.span, 2);
        }
    }

    fn mapping(
        &mut self,
        span: Span,
        header: impl FnOnce(&mut Self) -> Doc,
        targets: &[Path],
        assumptions: (&AssumptionClause, &AssumptionClause),
        valid_when: &[Expr],
        arms: &[Arm],
    ) {
        let (requires, grants) = assumptions;
        let first = requires
            .as_ref()
            .or(grants.as_ref())
            .map(|g| g.span)
            .or_else(|| valid_when.first().map(|e| e.span))
            .or_else(|| arms.first().map(|arm| arm.span));
        self.header(span, first, header);
        for (keyword, clause) in [("requires", requires), ("grants", grants)] {
            if let Some(clause) = clause {
                self.clause(clause.span, |f| {
                    f.laid(format!("{keyword} {}", paths_text(&clause.node)), |f| {
                        vec![format!("{keyword} ").into(), f.paths(&clause.node)]
                    })
                });
            }
        }
        for predicate in valid_when {
            self.clause(predicate.span, |f| {
                f.laid(format!("valid when {}", expr_text(predicate, 0)), |f| {
                    vec!["valid when ".into(), f.expr(predicate, 0)]
                })
            });
        }
        let shorthand = matches!(
            (targets, arms),
            ([target], [arm]) if arm.binders.is_empty() && arm.label.dotted() == target.dotted()
        );
        if shorthand {
            let arm = &arms[0];
            self.clause(arm.body.span, |f| {
                f.laid(format!("= {}", expr_text(&arm.body, 0)), |f| {
                    vec!["= ".into(), f.expr(&arm.body, 0)]
                })
            });
        } else {
            let open = self.block_open(span);
            self.clause(open, |_| "{".into());
            for arm in arms {
                self.line(arm.span, 4, false, |f| f.arm(arm, ""));
            }
            self.close_block(span, 2);
        }
    }

    fn obligation(
        &mut self,
        span: Span,
        header: impl FnOnce(&mut Self) -> Doc,
        judges: &[Spanned<Judge>],
        method: Option<&Method>,
    ) {
        self.header(
            span,
            judges
                .first()
                .map(|j| j.span)
                .or_else(|| method.map(|m| m.span)),
            header,
        );
        self.clauses(judges, method);
    }

    fn clauses(&mut self, judges: &[Spanned<Judge>], method: Option<&Method>) {
        for judge in judges {
            self.clause(judge.span, |f| f.judge(&judge.node));
        }
        let Some(method) = method else { return };
        let mut text = format!("by {}", method.name.text);
        if let Some(arg) = &method.arg {
            append_phrase(&mut text, &method_arg_text(arg));
        }
        self.clause(method.span, |_| text.into());
    }

    fn judge(&mut self, judge: &Judge) -> Doc {
        self.laid(judge_text(judge), |f| match judge {
            Judge::At(bindings) => vec!["at ".into(), f.bindings(bindings)],
            Judge::Witness(bindings) => vec!["witness ".into(), f.bindings(bindings)],
            Judge::Accept(expr) => vec!["accept ".into(), f.expr(expr, 0)],
            Judge::Assuming(paths) => vec!["assuming ".into(), f.paths(paths)],
            Judge::Expect { .. } => vec![judge_text(judge).into()],
        })
    }

    fn bindings(&mut self, bindings: &[Binding]) -> Doc {
        self.hanging(
            bindings,
            |binding| binding.name.span.start,
            |f, binding| match &binding.value {
                BindingValue::Exact(value) => {
                    vec![format!("{} = ", binding.name.text).into(), f.expr(value, 0)].into()
                }
                BindingValue::Interval { lo, hi } => {
                    format!("{} in {}", binding.name.text, interval_text(lo, hi)).into()
                }
            },
        )
    }

    fn fit_clause(&mut self, clause: &FitClause) -> Doc {
        self.laid(fit_clause_text(clause), |f| match clause {
            FitClause::Emit(items) => vec![f.block(
                "emit (".into(),
                items,
                |item| item.label.span.start,
                |f, item| {
                    vec![
                        format!("{}: {} = ", item.label.text, item.role.dotted()).into(),
                        f.expr(&item.expr, 0),
                    ]
                    .into()
                },
                f.closer(items.last().map_or(0, |item| item.expr.span.end)),
                ")",
            )],
            _ => vec![fit_clause_text(clause).into()],
        })
    }

    fn stage(&mut self, stage: &Stage) -> Doc {
        self.laid(stage_text(stage), |f| match stage {
            Stage::Value(expr) => vec!["value ".into(), f.expr(expr, 0)],
            Stage::Transform { var, body } => {
                vec![
                    format!("transform {} => ", var.text).into(),
                    f.expr(body, 0),
                ]
            }
            Stage::Shared { nuisance, along } => vec![
                format!("shared {} along ", nuisance.dotted()).into(),
                f.expr(along, 0),
            ],
            Stage::Bounded { name, bound, along } => vec![
                format!("bounded {}: ", name.text).into(),
                f.expr(bound, 0),
                " along ".into(),
                f.expr(along, 0),
            ],
            Stage::NoNoise(paths) => vec!["noise none assuming ".into(), f.paths(paths)],
            Stage::Noise { model, assuming } => {
                let mut parts = vec!["noise ".into(), f.expr(model, 0)];
                f.tail_paths(&mut parts, "assuming", assuming);
                parts
            }
            Stage::Select { mode, predicate } => vec![
                format!("select {} ", select_spelling(*mode)).into(),
                f.expr(predicate, 0),
            ],
            Stage::Conditioned {
                on,
                requires,
                valid_when,
            } => {
                let mut parts = vec![
                    format!("conditioned on {} requires ", on.text).into(),
                    f.paths(requires),
                ];
                if let Some(expr) = valid_when {
                    parts.push(" valid when ".into());
                    parts.push(f.expr(expr, 0));
                }
                parts
            }
            Stage::DerivedFrom(paths) => vec!["derived from ".into(), f.paths(paths)],
            Stage::Assuming(paths) => vec!["assuming ".into(), f.paths(paths)],
            Stage::Supersedes { target, unless } => vec![
                format!("supersedes {} when not ", target.dotted()).into(),
                f.paths(unless),
            ],
        })
    }

    fn scope_entry(&mut self, entry: &ScopeEntry) -> Doc {
        self.laid(scope_entry_text(entry), |f| match entry {
            ScopeEntry::AuditBlock {
                name,
                observed,
                accept,
                replacements,
                after,
            } => {
                let mut parts = vec![format!("check {}: ", name.text).into(), f.paths(observed)];
                if accept.is_empty() {
                    parts.push(" by exclusion_contour".into());
                } else {
                    parts.push(" accept ".into());
                    parts.push(f.exprs(accept));
                }
                for budget in replacements {
                    parts.push(" when ".into());
                    parts.push(f.paths(&budget.observed));
                    parts.push(" accept ".into());
                    parts.push(f.expr(&budget.accept, 0));
                }
                f.tail_paths(&mut parts, "after", after);
                parts
            }
            ScopeEntry::Obligation { target, after } => {
                let mut parts = vec![format!("check {}", target.dotted()).into()];
                f.tail_paths(&mut parts, "after", after);
                parts
            }
            ScopeEntry::Policy(ScopePolicy::Allow(paths)) => {
                vec!["allow ".into(), f.paths(paths)]
            }
            ScopeEntry::Policy(ScopePolicy::ShareWitness(paths)) => {
                vec!["share witness with ".into(), f.paths(paths)]
            }
            _ => vec![scope_entry_text(entry).into()],
        })
    }

    fn prop(&mut self, prop: &Prop) -> Doc {
        let mark = self.attached;
        let body: Vec<Doc> = match prop {
            Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => vec![
                format!(
                    "{} {} in {},",
                    quantifier_spelling(prop),
                    var.text,
                    domain_text(domain)
                )
                .into(),
                Doc::nest(vec![Doc::Break(" "), self.prop(body)]),
            ],
            Prop::Limit { var, to, lhs, rhs } => vec![
                format!("as {} -> ", var.text).into(),
                self.expr(to, 0),
                ", ".into(),
                self.expr(lhs, 0),
                " -> ".into(),
                self.expr(rhs, 0),
            ],
            Prop::Invariant {
                target,
                vars,
                images,
            } => vec![
                format!(
                    "invariant {} under ({}) -> ",
                    target.dotted(),
                    idents_text(vars)
                )
                .into(),
                self.block(
                    "(".into(),
                    images,
                    |image| image.span.start,
                    |f, image| f.expr(image, 0),
                    self.closer(images.last().map_or(0, |image| image.span.end)),
                    ")",
                ),
            ],
            Prop::Ode(ode) => self.ode(ode),
            Prop::Holds(expr) => return self.expr(expr, 0),
        };
        self.group(mark, body)
    }

    fn ode_bounds(&mut self, bounds: &Option<OdeBounds>, out: &mut Vec<Doc>) {
        if let Some(b) = bounds {
            out.push(" residual <= ".into());
            out.push(self.expr(&b.residual, 0));
            out.push(", error <= ".into());
            out.push(self.expr(&b.error, 0));
        }
    }

    fn ode(&mut self, ode: &Ode) -> Vec<Doc> {
        let inline = match ode.pieces.as_slice() {
            [piece] if piece.on.is_none() => Some(piece),
            _ => None,
        };
        let mut equations = Vec::new();
        let mut eq_end = 0;
        for (index, equation) in ode.equations.iter().enumerate() {
            if index > 0 {
                equations.push(",".into());
            }
            equations.push(self.sep(equation.state.span.start, " "));
            let surrogate = inline.and_then(|piece| {
                piece
                    .surrogates
                    .iter()
                    .find(|s| s.state.text == equation.state.text)
            });
            eq_end = surrogate
                .map(|s| {
                    s.bounds
                        .as_ref()
                        .map_or(s.value.span.end, |b| b.error.span.end)
                })
                .unwrap_or_else(|| {
                    equation
                        .within
                        .as_ref()
                        .map_or(equation.initial.span.end, |w| w.span.end)
                });
            equations.push(self.ode_equation(equation, surrogate));
        }
        let close = self.sep(self.closer(eq_end), " ");
        let mut out = vec![
            format!("ode {} in {} {{", ode.var.text, domain_text(&ode.domain)).into(),
            Doc::nest(equations),
            close,
            "}".into(),
        ];
        for piece in &ode.pieces {
            match &piece.on {
                None => self.ode_bounds(&piece.bounds, &mut out),
                Some(on) => {
                    out.push(self.sep(on.span.start, " "));
                    let mark = self.attached;
                    let lo = self.expr(&on.lo, 0);
                    let hi = self.expr(&on.hi, 0);
                    let mut surrogates = Vec::new();
                    let mut s_end = on.hi.span.end;
                    for (index, s) in piece.surrogates.iter().enumerate() {
                        if index > 0 {
                            surrogates.push(",".into());
                        }
                        surrogates.push(self.sep(s.state.span.start, " "));
                        let mut parts = vec![
                            format!("{} approx ", s.state.text).into(),
                            self.expr(&s.value, 0),
                        ];
                        self.ode_bounds(&s.bounds, &mut parts);
                        surrogates.push(parts.into());
                        s_end = s
                            .bounds
                            .as_ref()
                            .map_or(s.value.span.end, |b| b.error.span.end);
                    }
                    let piece_close = self.sep(self.closer(s_end), " ");
                    let mut piece_docs = vec![
                        "on [".into(),
                        lo,
                        ", ".into(),
                        hi,
                        "] {".into(),
                        Doc::nest(surrogates),
                        piece_close,
                        "}".into(),
                    ];
                    self.ode_bounds(&piece.bounds, &mut piece_docs);
                    out.push(self.group(mark, piece_docs));
                }
            }
        }
        out
    }

    fn ode_equation(&mut self, equation: &OdeEquation, surrogate: Option<&OdeSurrogate>) -> Doc {
        let mut parts = vec![
            format!("{}' = ", equation.state.text).into(),
            self.expr(&equation.rhs, 0),
            " from ".into(),
            self.expr(&equation.initial, 0),
        ];
        if let Some(within) = &equation.within {
            parts.push(" within ".into());
            parts.push(self.expr(within, 0));
        }
        if let Some(surrogate) = surrogate {
            parts.push(" approx ".into());
            parts.push(self.expr(&surrogate.value, 0));
            self.ode_bounds(&surrogate.bounds, &mut parts);
        }
        parts.into()
    }

    fn expr(&mut self, expr: &Expr, min_bp: u8) -> Doc {
        let bp = match &expr.kind {
            ExprKind::If { .. } | ExprKind::Let { .. } => 0,
            ExprKind::Binary { op, .. } if *op != BinOp::Pow => binary_spec(*op).1,
            ExprKind::Chain { .. } => CMP_BP,
            ExprKind::Unary { op, .. } => unary_spec(*op).1,
            ExprKind::Subscript { .. } | ExprKind::RowIndex { .. } | ExprKind::Index { .. } => {
                POSTFIX_BP
            }
            ExprKind::Call { args, .. } if !args.is_empty() => u8::MAX,
            ExprKind::Array(items) if !items.is_empty() => u8::MAX,
            ExprKind::Fold { .. } | ExprKind::Lookup { .. } | ExprKind::Deriv { .. } => u8::MAX,
            _ => return expr_text(expr, min_bp).into(),
        };
        let mark = self.attached;
        let end = expr.span.end;
        let inner = match &expr.kind {
            ExprKind::If { .. } => self.if_chain(expr),
            ExprKind::Let { .. } => self.let_chain(expr),
            ExprKind::Binary { .. } => self.operator_chain(expr, bp),
            ExprKind::Chain { first, links } => {
                let first = self.expr(first, CMP_BP + 1);
                let mut rest = Vec::new();
                for (op, rhs) in links {
                    rest.push(self.sep(rhs.span.start, " "));
                    rest.push(format!("{} ", cmp_spelling(*op)).into());
                    rest.push(self.expr(rhs, CMP_BP + 1));
                }
                vec![first, Doc::nest(rest)].into()
            }
            ExprKind::Unary { op, operand } => {
                let prefix = match op {
                    UnOp::Neg if expr_text(operand, bp).starts_with('-') => "- ",
                    UnOp::Neg => "-",
                    UnOp::Not => "not ",
                };
                vec![prefix.into(), self.expr(operand, bp)].into()
            }
            ExprKind::Subscript { base, index } | ExprKind::RowIndex { table: base, index } => {
                vec![
                    self.expr(base, POSTFIX_BP),
                    "[".into(),
                    self.expr(index, 0),
                    "]".into(),
                ]
                .into()
            }
            ExprKind::Index { base, column } => vec![
                self.expr(base, POSTFIX_BP),
                format!("[{}]", quoted(&column.value)).into(),
            ]
            .into(),
            ExprKind::Call { callee, args } => self.block(
                format!("{}(", callee.display_name()),
                args,
                |arg| {
                    arg.name
                        .as_ref()
                        .map_or(arg.value.span.start, |n| n.span.start)
                },
                |f, arg| match &arg.name {
                    Some(name) => {
                        vec![format!("{} = ", name.text).into(), f.expr(&arg.value, 0)].into()
                    }
                    None => f.expr(&arg.value, 0),
                },
                end,
                ")",
            ),
            ExprKind::Array(items) => self.block(
                "[".into(),
                items,
                |item| item.span.start,
                |f, item| f.expr(item, 0),
                end,
                "]",
            ),
            ExprKind::Fold {
                op,
                var,
                over,
                body,
            } => {
                let open = self.sep(var.span.start, "");
                let over = self.expr(over, 0);
                let slot = self.sep(body.span.start, " ");
                let body = self.expr(body, 0);
                vec![
                    format!("{}(", op.dotted()).into(),
                    Doc::nest(vec![
                        open,
                        format!("{} in ", var.text).into(),
                        over,
                        ",".into(),
                        slot,
                        body,
                    ]),
                    self.sep(end, ""),
                    ")".into(),
                ]
                .into()
            }
            ExprKind::Lookup {
                var,
                table,
                predicate,
                body,
            } => {
                let open = self.sep(var.span.start, "");
                let table = self.expr(table, 0);
                let predicate = self.expr(predicate, 0);
                let slot = self.sep(body.span.start, " ");
                let body = self.expr(body, 0);
                vec![
                    "lookup(".into(),
                    Doc::nest(vec![
                        open,
                        format!("{} in ", var.text).into(),
                        table,
                        " where ".into(),
                        predicate,
                        ",".into(),
                        slot,
                        body,
                    ]),
                    self.sep(end, ""),
                    ")".into(),
                ]
                .into()
            }
            ExprKind::Deriv { var, body } => {
                let open = self.sep(var.span.start, "");
                let slot = self.sep(body.span.start, " ");
                let body = self.expr(body, 0);
                vec![
                    "deriv(".into(),
                    Doc::nest(vec![open, format!("{},", var.dotted()).into(), slot, body]),
                    self.sep(end, ""),
                    ")".into(),
                ]
                .into()
            }
            _ => unreachable!("atoms return early"),
        };
        if bp < min_bp {
            let close = self.sep(end, "");
            self.group(
                mark,
                vec![
                    "(".into(),
                    Doc::nest(vec![Doc::Break(""), inner]),
                    close,
                    ")".into(),
                ],
            )
        } else {
            self.group(mark, inner)
        }
    }

    fn if_chain(&mut self, expr: &Expr) -> Doc {
        let mut parts = Vec::new();
        let mut current = expr;
        while let ExprKind::If { guard, yes, no } = &current.kind {
            parts.push("if ".into());
            parts.push(self.expr(guard, 0));
            parts.push(" then".into());
            let slot = self.sep(yes.span.start, " ");
            parts.push(Doc::nest(vec![slot, self.expr(yes, 0)]));
            parts.push(self.sep(no.span.start, " "));
            if matches!(no.kind, ExprKind::If { .. }) {
                parts.push("else ".into());
            } else {
                parts.push("else".into());
                parts.push(Doc::nest(vec![Doc::Break(" "), self.expr(no, 0)]));
            }
            current = no.as_ref();
        }
        parts.into()
    }

    fn let_chain(&mut self, expr: &Expr) -> Doc {
        let mut parts = Vec::new();
        let mut current = expr;
        while let ExprKind::Let { var, value, body } = &current.kind {
            parts.push(format!("let {} = ", var.text).into());
            parts.push(self.expr(value, 0));
            parts.push(" in".into());
            parts.push(self.sep(body.span.start, " "));
            current = body.as_ref();
        }
        parts.push(self.expr(current, 0));
        parts.into()
    }

    fn operator_chain(&mut self, expr: &Expr, level: u8) -> Doc {
        let mut links = Vec::new();
        let mut first = expr;
        while let ExprKind::Binary { op, lhs, rhs } = &first.kind
            && *op != BinOp::Pow
            && binary_spec(*op).1 == level
        {
            links.push((*op, rhs.as_ref()));
            first = lhs.as_ref();
        }
        let first = self.expr(first, level);
        let mut rest = Vec::new();
        for (op, rhs) in links.into_iter().rev() {
            let (spelling, _, rbp) = binary_spec(op);
            rest.push(self.sep(rhs.span.start, " "));
            rest.push(format!("{spelling} ").into());
            rest.push(self.expr(rhs, rbp));
        }
        vec![first, Doc::nest(rest)].into()
    }
}

pub fn goal_text(goal: &Goal) -> String {
    match goal {
        Goal::Prop(prop) => prop_text(prop),
        Goal::Relation {
            subject,
            verb,
            condition,
        } => format!(
            "{} {} {}",
            expr_text(subject, 0),
            verb_spelling(*verb),
            expr_text(condition, 0)
        ),
    }
}

pub(super) fn forecast_text(clause: &ForecastClause) -> String {
    match clause {
        ForecastClause::Null(n) => format!("null {}", n.text),
        ForecastClause::Alternative(n) => format!("alternative {}", n.text),
        ForecastClause::Unit(u) => format!("unit {}", quoted(&u.value)),
        ForecastClause::Sample { release, datasets } => format!(
            "sample {} uses [{}]",
            quoted(&release.value),
            join(datasets.iter().map(|s| quoted(&s.value)))
        ),
        ForecastClause::Selection(s) => format!("selection {}", quoted(&s.value)),
        ForecastClause::Row { label, weight } => {
            format!("row {} weight {weight}", quoted(&label.value))
        }
        ForecastClause::Constraint {
            label,
            coefficients,
            target,
            multiplier,
        } => {
            let mut text = format!(
                "constraint {} along [{}] = {target}",
                quoted(&label.value),
                coefficients.join(", ")
            );
            if let Some(value) = multiplier {
                text.push_str(&format!(" multiplier {value}"));
            }
            text
        }
        ForecastClause::Bias(b) => format!("bias {b}"),
        ForecastClause::Effect {
            label,
            bound,
            responses,
        } => format!(
            "effect {} bound {bound} along [{}]",
            quoted(&label.value),
            responses.join(", ")
        ),
        ForecastClause::Gaussian {
            correlation,
            sigma,
            repeats,
        } => {
            let mode = match correlation {
                Correlation::Independent => "independent".to_owned(),
                Correlation::Arbitrary => "arbitrary".to_owned(),
                Correlation::Matrix(m) => format!(
                    "correlation [{}]",
                    join(m.iter().map(|row| format!("[{}]", row.join(", "))))
                ),
            };
            format!("gaussian {mode} sigma {sigma} repeats {repeats}")
        }
        ForecastClause::Test { size, power } => format!("size {size} power {power}"),
    }
}

fn scope_entry_text(entry: &ScopeEntry) -> String {
    match entry {
        ScopeEntry::AuditBlock {
            name,
            observed,
            accept,
            replacements,
            after,
        } => {
            let mut text = format!("check {}: {}", name.text, paths_text(observed));
            if accept.is_empty() {
                text.push_str(" by exclusion_contour");
            } else {
                text.push_str(" accept ");
                text.push_str(&exprs_text(accept));
            }
            for budget in replacements {
                text.push(' ');
                text.push_str(&replacement_budget_text(budget));
            }
            append_paths(&mut text, "after", after);
            text
        }
        ScopeEntry::Obligation { target, after } => {
            let mut text = format!("check {}", target.dotted());
            append_paths(&mut text, "after", after);
            text
        }
        ScopeEntry::Policy(policy) => policy.text(),
        ScopeEntry::Open {
            name,
            response,
            phenomenon,
        } => {
            let mut text = format!("open {}", name.dotted());
            if let Some(r) = response {
                text.push_str(&format!(
                    ": {} ({}) -> {}",
                    r.kind.as_str(),
                    paths_text(&r.inputs),
                    r.output.dotted()
                ));
                append_paths(&mut text, "requires", &r.requires);
            }
            format!("{text} {}", quoted(&phenomenon.value))
        }
        ScopeEntry::Note { name, text } => match name {
            Some(name) => format!("note {} {}", name.dotted(), quoted(&text.value)),
            None => format!("note {}", quoted(&text.value)),
        },
    }
}

pub(crate) fn fit_clause_text(c: &FitClause) -> String {
    let ids = |v: &[Ident]| {
        v.iter()
            .map(|i| i.text.as_str())
            .collect::<Vec<_>>()
            .join(", ")
    };
    match c {
        FitClause::Pin(v, p) => format!(
            "pin {} from {}",
            if v.len() == 1 {
                v[0].text.clone()
            } else {
                format!("({})", ids(v))
            },
            p.dotted()
        ),
        FitClause::Projected {
            basis,
            rounding,
            discard_contrasts,
        } => {
            let mut text = format!("projected by {}", basis.dotted());
            if *discard_contrasts {
                text.push_str(" discard contrasts");
            }
            if let Some(bound) = rounding {
                text.push_str(&format!(" rounding <= {}", expr_text(bound, 0)));
            }
            text
        }
        FitClause::Free(id, None) => format!("free {}", id.text),
        FitClause::Free(id, Some((lo, hi))) => {
            format!("free {} in {}", id.text, interval_text(lo, hi))
        }
        FitClause::Valid(id, (lo, hi)) => {
            format!("valid {} in {}", id.text, interval_text(lo, hi))
        }
        FitClause::Defect(bound) => format!("defect <= {}", expr_text(bound, 0)),
        FitClause::View(id, v) => format!("view {}({})", id.text, ids(v)),
        FitClause::Emit(items) => format!(
            "emit ({})",
            items
                .iter()
                .map(|e| format!(
                    "{}: {} = {}",
                    e.label.text,
                    e.role.dotted(),
                    expr_text(&e.expr, 0)
                ))
                .collect::<Vec<_>>()
                .join(", ")
        ),
    }
}

fn coordinate_text(coordinate: &Coordinate) -> String {
    let mut text = format!("{}: {}", coordinate.name.text, coordinate.role.dotted());
    if let Some(source) = &coordinate.source {
        text.push_str(&format!(" from {}", quoted(&source.value)));
    }
    text
}

pub fn coordinates_text(coordinates: &[Coordinate]) -> String {
    if coordinates.is_empty() {
        String::new()
    } else {
        format!("({})", join(coordinates.iter().map(coordinate_text)))
    }
}

fn typed_label(name: &str, ty: &Type) -> String {
    let ty = type_text(ty);
    if ty == "Dimensionless" {
        name.into()
    } else {
        format!("{name}: {ty}")
    }
}

fn arm_text(arm: &Arm) -> String {
    let mut text = arm.label.dotted();
    if !arm.binders.is_empty() {
        text.push_str(&format!("({})", idents_text(&arm.binders)));
    }
    let mut text = format!("{text} = {}", expr_text(&arm.body, 0));
    for shift in &arm.shared {
        text.push_str(&format!(
            " shared {} along {}",
            shift.systematic.dotted(),
            expr_text(&shift.along, 0)
        ));
    }
    text
}

fn observable_type_text(ty: &Type) -> String {
    if let Type::Named { name, args, .. } = ty
        && name.text == "Scalar"
        && let [TypeArg::Name(role), rest @ ..] = args.as_slice()
    {
        let mut text = role.dotted();
        match rest {
            [TypeArg::Unit(unit)] => text.push_str(&format!(" as {}", unit_text(unit))),
            [TypeArg::Name(unit)] => text.push_str(&format!(" as {}", unit.dotted())),
            _ => {}
        }
        text
    } else {
        type_text(ty)
    }
}

fn literal_text(value: &Decimal) -> String {
    value
        .scientific
        .as_deref()
        .map(str::to_owned)
        .unwrap_or_else(|| decimal_text(value))
}

pub fn input_bound_text(bound: &RuleInputBound<'_>) -> String {
    let input = bound.modulus.map_or_else(
        || bound.role.to_owned(),
        |m| format!("mod({}, {})", bound.role, expr_text(m, 0)),
    );
    format!(
        "{} {} {}",
        input,
        cmp_spelling(bound.op),
        expr_text(bound.limit, 0)
    )
}

pub fn expr_text(expr: &Expr, min_bp: u8) -> String {
    let (text, bp) = match &expr.kind {
        ExprKind::Number(value) => (literal_text(value), u8::MAX),
        ExprKind::Quantity { value, unit } => (
            format!("{} {}", literal_text(value), unit_text(unit)),
            u8::MAX,
        ),
        ExprKind::Deriv { var, body } => (
            format!("deriv({}, {})", var.dotted(), expr_text(body, 0)),
            u8::MAX,
        ),
        ExprKind::If { guard, yes, no } => (
            format!(
                "if {} then {} else {}",
                expr_text(guard, 0),
                expr_text(yes, 0),
                expr_text(no, 0)
            ),
            0,
        ),
        ExprKind::Let { var, value, body } => (
            format!(
                "let {} = {} in {}",
                var.text,
                expr_text(value, 0),
                expr_text(body, 0)
            ),
            0,
        ),
        ExprKind::Str(text) => (quoted(text), u8::MAX),
        ExprKind::Name(path) => (path.display_name(), u8::MAX),
        ExprKind::Unary { op, operand } => {
            let (_, bp) = unary_spec(*op);
            let operand = expr_text(operand, bp);
            let prefix = match op {
                UnOp::Neg if operand.starts_with('-') => "- ",
                UnOp::Neg => "-",
                UnOp::Not => "not ",
            };
            (format!("{prefix}{operand}"), bp)
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let (spelling, lbp, rbp) = binary_spec(*op);
            let (left, right) = if *op == BinOp::Pow {
                let left = expr_text(lhs, lbp + 1);
                let left = if matches!(lhs.kind, ExprKind::Quantity { .. }) {
                    format!("({left})")
                } else {
                    left
                };
                let right_bp = if matches!(rhs.kind, ExprKind::Unary { op: UnOp::Neg, .. }) {
                    unary_spec(UnOp::Neg).1
                } else {
                    rbp
                };
                (left, expr_text(rhs, right_bp))
            } else {
                (expr_text(lhs, lbp), expr_text(rhs, rbp))
            };
            (
                if *op == BinOp::Pow {
                    format!("{left}^{right}")
                } else {
                    format!("{left} {spelling} {right}")
                },
                lbp,
            )
        }
        ExprKind::Chain { first, links } => {
            let mut text = expr_text(first, CMP_BP + 1);
            for (op, rhs) in links {
                append_phrase(&mut text, cmp_spelling(*op));
                append_phrase(&mut text, &expr_text(rhs, CMP_BP + 1));
            }
            (text, CMP_BP)
        }
        ExprKind::Call { callee, args } => (
            format!(
                "{}({})",
                callee.display_name(),
                join(args.iter().map(|arg| {
                    let value = expr_text(&arg.value, 0);
                    match &arg.name {
                        Some(name) => format!("{} = {value}", name.text),
                        None => value,
                    }
                }))
            ),
            u8::MAX,
        ),
        ExprKind::Fold {
            op,
            var,
            over,
            body,
        } => (
            format!(
                "{}({} in {}, {})",
                op.dotted(),
                var.text,
                expr_text(over, 0),
                expr_text(body, 0)
            ),
            u8::MAX,
        ),
        ExprKind::Array(items) => (format!("[{}]", exprs_text(items)), u8::MAX),
        ExprKind::Subscript { base, index } => (
            format!("{}[{}]", expr_text(base, POSTFIX_BP), expr_text(index, 0)),
            POSTFIX_BP,
        ),
        ExprKind::Lookup {
            var,
            table,
            predicate,
            body,
        } => (
            format!(
                "lookup({} in {} where {}, {})",
                var.text,
                expr_text(table, 0),
                expr_text(predicate, 0),
                expr_text(body, 0),
            ),
            u8::MAX,
        ),
        ExprKind::RowIndex { table, index } => (
            format!("{}[{}]", expr_text(table, POSTFIX_BP), expr_text(index, 0)),
            POSTFIX_BP,
        ),
        ExprKind::Index { base, column } => (
            format!("{}[{}]", expr_text(base, POSTFIX_BP), quoted(&column.value)),
            POSTFIX_BP,
        ),
        ExprKind::Hole(_) | ExprKind::Error => ("?".into(), u8::MAX),
    };
    if bp < min_bp {
        format!("({text})")
    } else {
        text
    }
}

fn stage_text(stage: &Stage) -> String {
    match stage {
        Stage::Value(expr) => format!("value {}", expr_text(expr, 0)),
        Stage::Transform { var, body } => {
            format!("transform {} => {}", var.text, expr_text(body, 0))
        }
        Stage::Shared { nuisance, along } => {
            format!("shared {} along {}", nuisance.dotted(), expr_text(along, 0))
        }
        Stage::Bounded { name, bound, along } => format!(
            "bounded {}: {} along {}",
            name.text,
            expr_text(bound, 0),
            expr_text(along, 0)
        ),
        Stage::NoNoise(paths) => format!("noise none assuming {}", paths_text(paths)),
        Stage::Noise { model, assuming } => {
            let mut text = format!("noise {}", expr_text(model, 0));
            append_paths(&mut text, "assuming", assuming);
            text
        }
        Stage::Select { mode, predicate } => format!(
            "select {} {}",
            select_spelling(*mode),
            expr_text(predicate, 0)
        ),
        Stage::Conditioned {
            on,
            requires,
            valid_when,
        } => {
            let mut text = format!(
                "conditioned on {} requires {}",
                on.text,
                paths_text(requires)
            );
            if let Some(expr) = valid_when {
                append_phrase(&mut text, "valid when");
                append_phrase(&mut text, &expr_text(expr, 0));
            }
            text
        }
        Stage::DerivedFrom(paths) => format!("derived from {}", paths_text(paths)),
        Stage::Assuming(paths) => format!("assuming {}", paths_text(paths)),
        Stage::Supersedes { target, unless } => format!(
            "supersedes {} when not {}",
            target.dotted(),
            paths_text(unless)
        ),
    }
}

fn judge_text(judge: &Judge) -> String {
    match judge {
        Judge::At(bindings) => format!("at {}", bindings_text(bindings)),
        Judge::Witness(bindings) => format!("witness {}", bindings_text(bindings)),
        Judge::Accept(expr) => format!("accept {}", expr_text(expr, 0)),
        Judge::Assuming(paths) => format!("assuming {}", paths_text(paths)),
        Judge::Expect { class, detail, by } => {
            let mut text = format!("expect {}", class.text);
            if let Some(detail) = detail {
                append_phrase(&mut text, &detail.text);
            }
            append_paths(&mut text, "from", by);
            text
        }
    }
}

pub fn prop_text(prop: &Prop) -> String {
    match prop {
        Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => {
            format!(
                "{} {} in {}, {}",
                quantifier_spelling(prop),
                var.text,
                domain_text(domain),
                prop_text(body)
            )
        }
        Prop::Limit { var, to, lhs, rhs } => format!(
            "as {} -> {}, {} -> {}",
            var.text,
            expr_text(to, 0),
            expr_text(lhs, 0),
            expr_text(rhs, 0)
        ),
        Prop::Invariant {
            target,
            vars,
            images,
        } => format!(
            "invariant {} under ({}) -> ({})",
            target.dotted(),
            idents_text(vars),
            exprs_text(images)
        ),
        Prop::Ode(ode) => ode_text(ode),
        Prop::Holds(expr) => expr_text(expr, 0),
    }
}

fn ode_text(ode: &Ode) -> String {
    let bounds = |b: &Option<OdeBounds>| {
        b.as_ref()
            .map(|b| {
                format!(
                    " residual <= {}, error <= {}",
                    expr_text(&b.residual, 0),
                    expr_text(&b.error, 0)
                )
            })
            .unwrap_or_default()
    };
    let inline = match ode.pieces.as_slice() {
        [piece] if piece.on.is_none() => Some(piece),
        _ => None,
    };
    let equations = ode
        .equations
        .iter()
        .map(|eq| {
            let surrogate = inline
                .and_then(|piece| {
                    piece
                        .surrogates
                        .iter()
                        .find(|s| s.state.text == eq.state.text)
                })
                .map(|s| format!(" approx {}{}", expr_text(&s.value, 0), bounds(&s.bounds)))
                .unwrap_or_default();
            format!(
                "{}' = {} from {}{}{}",
                eq.state.text,
                expr_text(&eq.rhs, 0),
                expr_text(&eq.initial, 0),
                eq.within
                    .as_ref()
                    .map(|d| format!(" within {}", expr_text(d, 0)))
                    .unwrap_or_default(),
                surrogate
            )
        })
        .collect::<Vec<_>>()
        .join(", ");
    let pieces = ode
        .pieces
        .iter()
        .map(|piece| match &piece.on {
            None => bounds(&piece.bounds),
            Some(on) => format!(
                " on [{}, {}] {{ {} }}{}",
                expr_text(&on.lo, 0),
                expr_text(&on.hi, 0),
                piece
                    .surrogates
                    .iter()
                    .map(|s| format!(
                        "{} approx {}{}",
                        s.state.text,
                        expr_text(&s.value, 0),
                        bounds(&s.bounds)
                    ))
                    .collect::<Vec<_>>()
                    .join(", "),
                bounds(&piece.bounds)
            ),
        })
        .collect::<String>();
    format!(
        "ode {} in {} {{ {} }}{}",
        ode.var.text,
        domain_text(&ode.domain),
        equations,
        pieces
    )
}

fn domain_text(domain: &Domain) -> String {
    match domain {
        Domain::Interval {
            lo,
            lo_closed,
            hi,
            hi_closed,
        } => format!(
            "{}{}, {}{}",
            if *lo_closed { '[' } else { '(' },
            expr_text(lo, 0),
            expr_text(hi, 0),
            if *hi_closed { ']' } else { ')' },
        ),
        Domain::Family(path) => path.dotted(),
    }
}

pub fn type_text(ty: &Type) -> String {
    match ty {
        Type::Named { name, args, .. } if args.is_empty() => name.text.clone(),
        Type::Named { name, args, .. } => format!(
            "{}[{}]",
            name.text,
            join(args.iter().map(|arg| match arg {
                TypeArg::Name(path) => path.dotted(),
                TypeArg::Unit(unit) => unit_text(unit),
                TypeArg::Scaled(scaled) => format!(
                    "{} {}",
                    literal_text(&scaled.scale),
                    scaled
                        .unit
                        .as_ref()
                        .map_or_else(|| "Dimensionless".to_owned(), unit_text)
                ),
            }))
        ),
        Type::Unit(unit) => unit_text(unit),
    }
}

fn def_text(def: &Def) -> String {
    let mut text = format!("def {}{}", def.name.text, params_text(&def.params));
    if let Some(ty) = &def.ty {
        text.push_str(": ");
        text.push_str(&type_text(ty));
    }
    if let Some(guard) = &def.guard {
        append_phrase(&mut text, "when");
        append_phrase(&mut text, &expr_text(guard, 0));
    }
    append_phrase(&mut text, "=");
    append_phrase(&mut text, &expr_text(&def.body, 0));
    if let Some(fixed) = &def.fixed {
        append_phrase(
            &mut text,
            &format!(
                "fixed from {} assuming {}",
                fixed.source.dotted(),
                fixed.premise.dotted()
            ),
        );
    }
    text
}

fn bound_magnitude(expr: &Expr, unit: &UnitExpr) -> Option<String> {
    match &expr.kind {
        ExprKind::Quantity {
            value,
            unit: actual,
        } if unit_text(actual) == unit_text(unit) => Some(literal_text(value)),
        ExprKind::Unary {
            op: UnOp::Neg,
            operand,
        } => Some(format!("-{}", bound_magnitude(operand, unit)?)),
        _ => None,
    }
}

fn param_text(param: &Param) -> String {
    let name = match &param.axis {
        Some(axis) => format!(
            "{}({} in {})",
            param.name.text,
            axis.var.text,
            expr_text(&axis.range, 0)
        ),
        None => param.name.text.clone(),
    };
    let mut text = typed_label(&name, &param.ty);
    if let Some(call) = &param.backend {
        text.push_str(&format!(" from {}", expr_text(call, 0)));
    }
    if let Some((lo, hi)) = &param.bounds {
        if let Type::Unit(unit) = &param.ty
            && let (Some(low), Some(high)) = (bound_magnitude(lo, unit), bound_magnitude(hi, unit))
        {
            return format!("{} in [{low}, {high}] {}", param.name.text, unit_text(unit));
        }
        text.push_str(&format!(" in [{}, {}]", expr_text(lo, 0), expr_text(hi, 0)));
    }
    text
}

fn params_text(params: &[Param]) -> String {
    if params.is_empty() {
        String::new()
    } else {
        format!("({})", join(params.iter().map(param_text)))
    }
}

fn append_phrase(output: &mut String, phrase: &str) {
    output.push(' ');
    output.push_str(phrase);
}

fn append_paths(output: &mut String, keyword: &str, paths: &[Path]) {
    if !paths.is_empty() {
        append_phrase(output, keyword);
        append_phrase(output, &paths_text(paths));
    }
}

fn interval_unit(expr: &Expr) -> Option<&UnitExpr> {
    match &expr.kind {
        ExprKind::Quantity { unit, .. } => Some(unit),
        ExprKind::Unary {
            op: UnOp::Neg,
            operand,
        } => interval_unit(operand),
        _ => None,
    }
}

fn interval_text(lo: &Expr, hi: &Expr) -> String {
    if let Some(unit) = interval_unit(lo)
        && let (Some(low), Some(high)) = (bound_magnitude(lo, unit), bound_magnitude(hi, unit))
    {
        format!("[{low}, {high}] {}", unit_text(unit))
    } else {
        format!("[{}, {}]", expr_text(lo, 0), expr_text(hi, 0))
    }
}

pub fn bindings_text(bindings: &[Binding]) -> String {
    join(bindings.iter().map(|b| match &b.value {
        BindingValue::Exact(value) => format!("{} = {}", b.name.text, expr_text(value, 0)),
        BindingValue::Interval { lo, hi } => {
            format!("{} in {}", b.name.text, interval_text(lo, hi))
        }
    }))
}

fn idents_text(idents: &[Ident]) -> String {
    join(idents.iter().map(|ident| ident.text.as_str()))
}

fn paths_text(paths: &[Path]) -> String {
    join(paths.iter().map(Path::dotted))
}

pub fn replacement_budget_text(budget: &ReplacementBudget) -> String {
    format!(
        "when {} accept {}",
        paths_text(&budget.observed),
        expr_text(&budget.accept, 0)
    )
}

fn exprs_text(exprs: &[Expr]) -> String {
    join(exprs.iter().map(|expr| expr_text(expr, 0)))
}

fn join<S: AsRef<str>>(parts: impl IntoIterator<Item = S>) -> String {
    let mut out = String::new();
    for (i, part) in parts.into_iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        out.push_str(part.as_ref());
    }
    out
}
