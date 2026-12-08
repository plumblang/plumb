use super::{CMP_BP, POSTFIX_BP, binary_spec, cmp_spelling, unary_spec};
use crate::ast::*;
use crate::lexer::{Token, TokenKind, lex};
use crate::span::{SourceFile, Span, Spanned};

pub(super) fn layer_spelling(layer: Layer) -> &'static str {
    match layer {
        Layer::Measurement => "measurement",
        Layer::Inference => "inference",
        Layer::Prediction => "prediction",
    }
}

pub(super) fn select_spelling(mode: SelectMode) -> &'static str {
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

fn unit_declaration_text(symbol: &Ident, scale: Option<&Expr>) -> String {
    match scale {
        Some(scale) => format!("{} = {}", symbol.text, expr_text(scale, 0)),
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
        output: String::new(),
    };
    for import in &module.imports {
        let mut text = format!("import {}", import.path.dotted());
        if !import.items.is_empty() {
            let items = join(import.items.iter().map(|item| match &item.alias {
                Some(alias) => format!("{} as {}", item.name.text, alias.text),
                None => item.name.text.clone(),
            }));
            text.push_str(&format!(" ({items})"));
        }
        formatter.line(import.span, 0, false, text);
    }
    let mut index = 0;
    let mut groups = module.groups.iter().peekable();
    while index < module.items.len() || groups.peek().is_some() {
        if let Some(group) = groups.next_if(|g| g.first == index) {
            let entries = &module.items[index..index + group.count];
            formatter.header(
                group.span,
                entries.first().map(|i| i.span),
                format!("{} {{", group.header),
            );
            for item in entries {
                let (mut text, doc) = match &item.kind {
                    ItemKind::Role { name, ty, doc } => {
                        (typed_label(role_leaf(&name.dotted()), ty), doc.as_ref())
                    }
                    ItemKind::Assumption {
                        name, statement, ..
                    } => (name.dotted(), statement.as_ref()),
                    ItemKind::Unit {
                        symbol,
                        scale,
                        authority,
                    } => (
                        unit_declaration_text(symbol, scale.as_ref()),
                        Some(authority),
                    ),
                    _ => unreachable!(),
                };
                if let Some(doc) = doc {
                    append_phrase(&mut text, &quoted(&doc.value));
                }
                formatter.clause(item.span, text);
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
    output: String,
}

impl Formatter<'_> {
    fn line(&mut self, span: Span, indent: usize, section: bool, text: String) {
        self.trailing_comment(span.start);
        if section && !self.output.is_empty() {
            self.output.push('\n');
        }
        while let Some(comment) = self.comments.next_if(|comment| comment.start < span.end) {
            self.comment(comment, indent);
        }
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

    fn header(&mut self, item: Span, first_child: Option<Span>, text: String) {
        let mut span = item;
        if let Some(child) = first_child {
            let at = self
                .tokens
                .partition_point(|token| token.span.start < child.start);
            if let Some(previous) = at.checked_sub(1).and_then(|index| self.tokens.get(index)) {
                span.end = previous.span.end;
            }
        }
        self.line(span, 0, true, text);
    }

    fn clause(&mut self, span: Span, text: String) {
        self.line(span, 2, false, text);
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
            "}".into(),
        );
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
                let mut text = format!("assumption {}: {}", name.dotted(), kind.text);
                if let Some(statement) = statement {
                    append_phrase(&mut text, &quoted(&statement.value));
                }
                self.header(span, None, text);
                if let Some(states) = states {
                    self.clause(span, format!("states {}", prop_text(states)));
                }
            }
            ItemKind::Catalogue { name, statement } => self.header(
                span,
                None,
                format!("catalogue {}: {}", name.text, quoted(&statement.value)),
            ),
            ItemKind::Release {
                name,
                statement,
                objects,
                covariance,
            } => {
                self.header(
                    span,
                    None,
                    format!("release {}: {}", name.text, quoted(&statement.value)),
                );
                for (key, path) in [("objects", objects), ("covariance", covariance)] {
                    if let Some(path) = path {
                        self.clause(path.span, format!("{key} {}", path.dotted()));
                    }
                }
            }
            ItemKind::Artifact { name, ty, pins } => {
                self.header(
                    span,
                    pins.first().map(|pin| pin.span),
                    format!("artifact {}: {}", name.text, type_text(ty)),
                );
                for pin in pins {
                    let text = match &pin.node {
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
                        Pin::Rows(count) => format!("rows {count}"),
                        Pin::Includes(paths) => format!("includes {}", paths_text(paths)),
                    };
                    self.clause(pin.span, text);
                }
            }
            ItemKind::Table {
                name,
                columns,
                rows,
            } => {
                self.header(
                    span,
                    rows.first().map(|row| row.span),
                    format!("table {}({})", name.text, idents_text(columns)),
                );
                for row in rows {
                    self.clause(
                        row.span,
                        format!("| {} => {}", row.label.text, exprs_text(&row.cells)),
                    );
                }
            }
            ItemKind::Nuisance {
                name,
                ty,
                prior,
                assuming,
            } => {
                let mut text = format!(
                    "nuisance {}: {} ~ {}",
                    name.text,
                    type_text(ty),
                    expr_text(prior, 0)
                );
                append_paths(&mut text, "assuming", assuming);
                self.header(span, None, text);
            }
            ItemKind::Convention {
                name,
                ty,
                value,
                authority,
            } => {
                let mut text = format!(
                    "convention {}: {} = {}",
                    name.text,
                    type_text(ty),
                    expr_text(value, 0)
                );
                if let Some(authority) = authority {
                    append_phrase(&mut text, &quoted(&authority.value));
                }
                self.header(span, None, text);
            }
            ItemKind::Unit {
                symbol,
                scale,
                authority,
            } => {
                let mut text = format!("unit {}", unit_declaration_text(symbol, scale.as_ref()));
                append_phrase(&mut text, &quoted(&authority.value));
                self.header(span, None, text);
            }
            ItemKind::Bounded {
                name,
                bound,
                assuming,
            } => {
                let mut text = format!("bounded {}: {}", name.text, expr_text(bound, 0));
                append_paths(&mut text, "assuming", assuming);
                self.header(span, None, text);
            }
            ItemKind::Observable {
                layer,
                name,
                ty,
                stages,
                reading,
            } => {
                let mut header = format!(
                    "{} {}: {}",
                    layer_spelling(*layer),
                    name.text,
                    observable_type_text(ty)
                );
                let tail = if let Some(reading) = reading {
                    header.push_str(&format!(
                        " = {} +- {}",
                        expr_text(&reading.center, 0),
                        expr_text(&reading.sigma, 0)
                    ));
                    if let Some(unit) = &reading.unit {
                        append_phrase(&mut header, &unit_text(unit));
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
                    header.push_str(" {");
                }
                self.header(span, tail.first().map(|s| s.span), header);
                for stage in tail {
                    self.clause(stage.span, stage_text(&stage.node));
                }
                if braced {
                    self.close_block(span, 0);
                }
            }
            ItemKind::Role { name, ty, doc } => {
                let mut text = format!("role {}", typed_label(&name.dotted(), ty));
                if let Some(doc) = doc {
                    append_phrase(&mut text, &quoted(&doc.value));
                }
                self.header(span, None, text);
            }
            ItemKind::AssumptionBundle { name, assumptions } => self.header(
                span,
                None,
                format!(
                    "assumptions {} = {}",
                    name.dotted(),
                    paths_text(assumptions)
                ),
            ),
            ItemKind::Mixin {
                name,
                members,
                predictions,
            } => {
                self.theory_body(
                    span,
                    format!("mixin {}", name.text),
                    members,
                    predictions,
                    false,
                );
            }
            ItemKind::Theory {
                name,
                extends,
                variant,
                without,
                members,
            } => {
                let keyword = if *variant { "variant" } else { "theory" };
                let mut header = format!("{keyword} {}", name.text);
                if let Some(parent) = extends {
                    append_phrase(&mut header, if *variant { "of" } else { "extends" });
                    append_phrase(&mut header, &parent.dotted());
                }
                if !without.is_empty() {
                    append_phrase(&mut header, &format!("without {}", paths_text(without)));
                }
                self.theory_body(span, header, members, predictions, *variant);
            }
            ItemKind::Def(def) => self.header(span, None, def_text(def)),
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
                    .map(|c| (c.span, fit_clause_text(&c.node)))
                    .chain(fit.judges.iter().map(|j| (j.span, judge_text(&j.node))))
                    .collect();
                clauses.sort_by_key(|(span, _)| span.start);
                self.header(
                    span,
                    Some(clauses.first().map_or(fit.method.span, |c| c.0)),
                    format!(
                        "fit {}: {} ~ {model}",
                        fit.name.text,
                        paths_text(&fit.observed)
                    ),
                );
                for (at, line) in clauses {
                    self.clause(at, line);
                }
                self.clause(fit.method.span, format!("by {}", fit.method.name.text));
            }
            ItemKind::Correlated {
                name,
                pair,
                cov,
                assuming,
            } => {
                let mut text = format!(
                    "correlated {}: {} cov {}",
                    name.text,
                    paths_text(pair),
                    expr_text(cov, 0)
                );
                if !assuming.is_empty() {
                    text.push_str(&format!(" assuming {}", paths_text(assuming)));
                }
                self.header(span, None, text);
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
                self.mapping(span, text, targets, (requires, grants), valid_when, arms);
            }
            ItemKind::Condition { name, params, body } => {
                self.header(
                    span,
                    None,
                    format!(
                        "condition {}{} = {}",
                        name.text,
                        params_text(params),
                        prop_text(body)
                    ),
                );
            }
            ItemKind::Claim {
                name,
                goal,
                discharges,
                judges,
                method,
            } => {
                let goal = match goal {
                    None => {
                        let text =
                            format!("claim {} discharges {}", name.text, paths_text(discharges));
                        self.obligation(span, text, judges, method);
                        return;
                    }
                    Some(Goal::Prop(prop)) => prop_text(prop),
                    Some(Goal::Relation {
                        subject,
                        verb,
                        condition,
                    }) => format!(
                        "{} {} {}",
                        expr_text(subject, 0),
                        verb_spelling(*verb),
                        expr_text(condition, 0)
                    ),
                };
                let text = format!("claim {}: {goal}", name.text);
                if let (Some(first), Some(last)) = (discharges.first(), discharges.last()) {
                    let keyword = self
                        .tokens
                        .partition_point(|token| token.span.start < first.span.start)
                        - 1;
                    let clause =
                        Span::new(span.file, self.tokens[keyword].span.start, last.span.end);
                    let split = judges.partition_point(|judge| judge.span.start < clause.start);
                    let child = if split > 0 { judges[0].span } else { clause };
                    self.header(span, Some(child), text);
                    for judge in &judges[..split] {
                        self.clause(judge.span, judge_text(&judge.node));
                    }
                    self.clause(clause, format!("discharges {}", paths_text(discharges)));
                    self.clauses(&judges[split..], method);
                } else {
                    self.obligation(span, text, judges, method);
                }
            }
            ItemKind::Compare {
                name,
                observed,
                model,
                judges,
                method,
            } => {
                self.obligation(
                    span,
                    format!(
                        "compare {}: {} ~ {}",
                        name.text,
                        paths_text(observed),
                        expr_text(model, 0)
                    ),
                    judges,
                    method,
                );
            }
            ItemKind::Scope { name, entries } => {
                self.header(
                    span,
                    entries.first().map(|entry| entry.span),
                    format!("scope {} {{", name.dotted()),
                );
                for entry in entries {
                    let text = match &entry.node {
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
                        ScopeEntry::Open { name, phenomenon } => {
                            format!("open {} {}", name.dotted(), quoted(&phenomenon.value))
                        }
                        ScopeEntry::Note { name, text } => match name {
                            Some(name) => format!("note {} {}", name.dotted(), quoted(&text.value)),
                            None => format!("note {}", quoted(&text.value)),
                        },
                    };
                    self.clause(entry.span, text);
                }
                self.close_block(span, 0);
            }
            ItemKind::Audit { theory, scope } => self.header(
                span,
                None,
                format!("audit {} against {}", theory.dotted(), scope.dotted()),
            ),
            ItemKind::Error => {}
        }
    }

    fn theory_body(
        &mut self,
        span: Span,
        mut header: String,
        members: &[Spanned<Member>],
        predictions: &[Item],
        variant: bool,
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
        self.header(span, first, header);
        while members.peek().is_some() || predictions.peek().is_some() {
            if let Some(member) = members.next_if(|m| {
                predictions
                    .peek()
                    .is_none_or(|p| m.span.start < p.span.start)
            }) {
                let text = match &member.node {
                    Member::Param(p) if variant => format!("free {}", param_text(p)),
                    Member::Param(p) => param_text(p),
                    Member::Assume(paths) => format!("assume {}", paths_text(paths)),
                    Member::Relax(paths) => format!("relax {}", paths_text(paths)),
                    Member::Include(path) => format!("include {}", path.dotted()),
                    Member::Where(expr) => format!("where {}", expr_text(expr, 0)),
                    Member::Def(def) if variant => format!("swap {}", def_text(def)),
                    Member::Def(def) => def_text(def),
                };
                self.clause(member.span, text);
            } else if let Some(prediction) = predictions.next() {
                self.prediction(prediction, variant);
            }
        }
        self.close_block(span, 0);
    }

    fn prediction(&mut self, item: &Item, variant: bool) {
        let keyword = if variant { "swap predict" } else { "predict" };
        let ItemKind::Predict {
            name,
            theory,
            arms,
            grants,
            ..
        } = &item.kind
        else {
            unreachable!()
        };
        let id = &name.text[theory.dotted().len() + 1..];
        if let [arm] = arms.as_slice()
            && !self.file.slice(item.span).ends_with('}')
            && id == arm.label.dotted()
        {
            self.clause(
                Span::new(item.span.file, item.span.start, arm.span.end),
                format!("{keyword} {}", arm_text(arm)),
            );
            if let Some(g) = grants {
                self.line(
                    g.span,
                    4,
                    false,
                    format!("assuming {}", paths_text(&g.node)),
                );
            }
        } else {
            let mut header = if name.span == arms[0].label.span {
                keyword.into()
            } else {
                format!("{keyword} {id}")
            };
            if let Some(g) = grants {
                append_paths(&mut header, "assuming", &g.node);
            }
            header.push_str(" {");
            let open = self.block_open(item.span);
            self.line(
                Span::new(item.span.file, item.span.start, open.end),
                2,
                false,
                header,
            );
            for arm in arms {
                self.line(arm.span, 4, false, arm_text(arm));
            }
            self.close_block(item.span, 2);
        }
    }

    fn mapping(
        &mut self,
        span: Span,
        header: String,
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
        if let Some(requirement) = requires {
            self.clause(
                requirement.span,
                format!("requires {}", paths_text(&requirement.node)),
            );
        }
        if let Some(grants) = grants {
            self.clause(grants.span, format!("grants {}", paths_text(&grants.node)));
        }
        for predicate in valid_when {
            self.clause(
                predicate.span,
                format!("valid when {}", expr_text(predicate, 0)),
            );
        }
        let shorthand = matches!(
            (targets, arms),
            ([target], [arm]) if arm.binders.is_empty() && arm.label.dotted() == target.dotted()
        );
        if shorthand {
            let arm = &arms[0];
            self.clause(arm.body.span, format!("= {}", expr_text(&arm.body, 0)));
        } else {
            let open = self.block_open(span);
            self.clause(open, "{".into());
            for arm in arms {
                self.line(arm.span, 4, false, arm_text(arm));
            }
            self.close_block(span, 2);
        }
    }

    fn obligation(&mut self, span: Span, text: String, judges: &[Spanned<Judge>], method: &Method) {
        self.header(
            span,
            Some(judges.first().map_or(method.span, |judge| judge.span)),
            text,
        );
        self.clauses(judges, method);
    }

    fn clauses(&mut self, judges: &[Spanned<Judge>], method: &Method) {
        for judge in judges {
            self.clause(judge.span, judge_text(&judge.node));
        }
        let mut text = format!("by {}", method.name.text);
        if let Some(arg) = &method.arg {
            append_phrase(&mut text, &method_arg_text(arg));
        }
        self.clause(method.span, text);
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
    format!("{text} = {}", expr_text(&arm.body, 0))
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
        ExprKind::Error => ("?".into(), u8::MAX),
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

fn prop_text(prop: &Prop) -> String {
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
