use super::analysis::{Document, contains};
use super::protocol::Range;
use plumb_domain::AssumptionKind;
use plumb_syntax::ast::*;
use plumb_syntax::lexer::{Kw, TokenKind};
use plumb_syntax::parser::{coordinates_text, expr_text, type_text};
use plumb_syntax::span::Span;
use serde::Serialize;

#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Module = 2,
    Namespace = 3,
    Class = 5,
    Field = 8,
    Function = 12,
    Variable = 13,
    Constant = 14,
    Array = 18,
    Struct = 23,
}

pub(super) struct Symbol {
    pub name: String,
    pub span: Span,
    pub selection: Span,
    detail: String,
    signature: String,
    doc: Option<String>,
    kind: Kind,
    children: Vec<Symbol>,
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct DocumentSymbol<'a> {
    name: &'a str,
    detail: &'a str,
    kind: u8,
    range: Range,
    selection_range: Range,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    children: Vec<DocumentSymbol<'a>>,
}

impl Symbol {
    fn new(name: String, detail: &str, kind: Kind, span: Span, name_span: Span) -> Self {
        let selection = if name_span.start >= span.start && name_span.end <= span.end {
            name_span
        } else {
            Span::new(span.file, span.start, span.start)
        };
        Self {
            signature: format!("{detail} {name}"),
            name,
            detail: detail.into(),
            kind,
            span,
            selection,
            doc: None,
            children: Vec::new(),
        }
    }

    fn ident(id: &Ident, detail: &str, kind: Kind, span: Span) -> Self {
        Self::new(id.text.clone(), detail, kind, span, id.span)
    }

    fn path(path: &Path, detail: &str, kind: Kind, span: Span) -> Self {
        Self::new(path.dotted(), detail, kind, span, path.span)
    }

    fn with_override(mut self, is_override: bool) -> Self {
        if is_override {
            self.signature.insert_str(0, "override ");
        }
        self
    }

    fn typed(mut self, ty: &Type) -> Self {
        let text = type_text(ty);
        self.signature.push_str(&format!(": {text}"));
        self.detail.push_str(&format!(" · {text}"));
        self
    }

    fn documented(mut self, doc: Option<&StrLit>) -> Self {
        self.doc = doc.map(|s| s.value.clone());
        self
    }

    pub fn detail(&self) -> &str {
        &self.detail
    }

    pub fn markdown(&self) -> String {
        let mut text = markdown_code(&self.signature);
        if let Some(doc) = &self.doc {
            text.push_str("\n\n");
            text.push_str(doc);
        }
        text
    }

    pub fn document_symbol(&self, doc: &Document) -> DocumentSymbol<'_> {
        DocumentSymbol {
            name: &self.name,
            detail: &self.detail,
            kind: self.kind as u8,
            range: doc.range(self.span),
            selection_range: doc.range(self.selection),
            children: self
                .children
                .iter()
                .map(|child| child.document_symbol(doc))
                .collect(),
        }
    }

    pub fn at_selection(&self, offset: u32) -> Option<&Self> {
        if !contains(self.span, offset) {
            return None;
        }
        self.children
            .iter()
            .find_map(|child| child.at_selection(offset))
            .or_else(|| contains(self.selection, offset).then_some(self))
    }

    pub fn member(&self, name: &str) -> Option<&Self> {
        self.children.iter().find(|child| match child.detail() {
            "include" | "assume" | "relax" => false,
            "predict" => child
                .name
                .strip_prefix(&self.name)
                .and_then(|local| local.strip_prefix('.'))
                .is_some_and(|local| local == name),
            _ => child.name == name,
        })
    }

    pub fn local(&self, name: &str, offset: u32) -> Option<&Self> {
        if !contains(self.span, offset) {
            return None;
        }
        self.children
            .iter()
            .find_map(|child| child.local(name, offset))
            .or_else(|| {
                self.children.iter().find(|child| {
                    child.name == name
                        && (child.kind == Kind::Variable
                            || (self.kind == Kind::Class && child.kind == Kind::Function))
                })
            })
    }

    pub fn find(&self, name: &str) -> Option<&Self> {
        if self.name == name && self.kind != Kind::Module && self.kind != Kind::Namespace {
            return Some(self);
        }
        if matches!(self.kind, Kind::Namespace | Kind::Class) || self.detail == "scope" {
            return self.children.iter().find_map(|child| {
                let symbol = child.find(name)?;
                (matches!(self.kind, Kind::Namespace)
                    || symbol.detail == "predict"
                    || symbol.detail == "open")
                    .then_some(symbol)
            });
        }
        None
    }
}

pub(super) fn markdown_code(code: &str) -> String {
    format!("```plumb\n{code}\n```")
}

fn param(p: &Param, span: Span, label: &str) -> Symbol {
    let mut symbol = Symbol::ident(&p.name, label, Kind::Variable, span);
    if let Some(axis) = &p.axis {
        symbol.signature.push_str(&format!(
            "({} in {})",
            axis.var.text,
            expr_text(&axis.range, 0)
        ));
    }
    symbol.typed(&p.ty)
}

fn params_signature(symbol: &mut Symbol, params: &[Param]) {
    if !params.is_empty() {
        let mut parts = Vec::new();
        for p in params {
            let end = match &p.ty {
                Type::Named { span, .. } => span.end,
                Type::Unit(unit) => unit.span.end,
            };
            let span = Span::new(
                p.name.span.file,
                p.name.span.start,
                end.max(p.name.span.end),
            );
            symbol.children.push(param(p, span, "parameter"));
            parts.push(format!("{}: {}", p.name.text, type_text(&p.ty)));
        }
        symbol
            .signature
            .push_str(&format!("({})", parts.join(", ")));
    }
}

fn definition(def: &Def, span: Span) -> Symbol {
    let mut symbol = Symbol::ident(&def.name, "def", Kind::Function, span);
    params_signature(&mut symbol, &def.params);
    if let Some(ty) = &def.ty {
        symbol = symbol.typed(ty);
    }
    symbol
}

fn arm_symbol(arm: &Arm) -> Symbol {
    let mut arm_symbol = Symbol::path(
        &arm.label,
        "arm",
        Kind::Field,
        arm.span.merge(arm.label.span),
    );
    arm_symbol.children = arm
        .binders
        .iter()
        .map(|id| Symbol::ident(id, "parameter", Kind::Variable, id.span))
        .collect();
    arm_symbol
}

fn item(doc: &Document, item: &Item) -> Option<Symbol> {
    use ItemKind::*;
    let span = item.span;
    let ident = |name, detail, kind| Symbol::ident(name, detail, kind, span);
    let path = |name, detail, kind| Symbol::path(name, detail, kind, span);
    let mut symbol = match &item.kind {
        Assumption {
            name,
            kind,
            statement,
            ..
        } => {
            let mut s = path(name, "assumption", Kind::Constant).documented(statement.as_ref());
            s.signature.push_str(&format!(": {}", kind.text));
            s.detail.push_str(&format!(" · {}", kind.text));
            s
        }
        AssumptionBundle { name, .. } => path(name, "assumptions", Kind::Constant),
        Catalogue { name, statement } => {
            ident(name, "catalogue", Kind::Struct).documented(Some(statement))
        }
        Release {
            name, statement, ..
        } => ident(name, "release", Kind::Struct).documented(Some(statement)),
        Artifact { name, ty, .. } => ident(name, "artifact", Kind::Array).typed(ty),
        Table {
            name,
            columns,
            rows,
        } => {
            let mut s = ident(name, "table", Kind::Array);
            s.children.extend(
                columns
                    .iter()
                    .map(|id| Symbol::ident(id, "column", Kind::Field, id.span)),
            );
            s.children.extend(
                rows.iter()
                    .map(|row| Symbol::ident(&row.label, "row", Kind::Field, row.span)),
            );
            s
        }
        Nuisance { name, ty, .. } => ident(name, "nuisance", Kind::Variable).typed(ty),
        Convention {
            name,
            ty,
            value,
            authority,
        } => {
            let mut s = ident(name, "convention", Kind::Constant)
                .typed(ty)
                .documented(authority.as_ref());
            s.signature
                .push_str(&format!(" = {}", doc.source.slice(value.span)));
            s
        }
        Unit {
            symbol,
            signature,
            scale,
            authority,
        } => {
            let mut s = ident(symbol, "unit", Kind::Constant).documented(Some(authority));
            if let Some(signature) = signature {
                s.signature.push_str(&format!(
                    " {}: {}",
                    doc.source.slice(signature.name.span),
                    doc.source.slice(signature.dimension.span)
                ));
            }
            if let Some(scale) = scale {
                s.signature
                    .push_str(&format!(" = {}", doc.source.slice(scale.span)));
            }
            s
        }
        Bounded { name, .. } => ident(name, "bounded", Kind::Variable),
        Observable {
            layer,
            name,
            ty,
            stages,
            ..
        } => {
            let label = match layer {
                Layer::Measurement => "measurement",
                Layer::Inference => "inference",
                Layer::Prediction => "prediction",
            };
            let mut s = ident(name, label, Kind::Constant).typed(ty);
            s.children
                .extend(stages.iter().filter_map(|stage| match &stage.node {
                    Stage::Bounded { name, .. } => {
                        Some(Symbol::ident(name, "bounded", Kind::Field, stage.span))
                    }
                    _ => None,
                }));
            s
        }
        Role {
            name,
            ty,
            coordinates,
            doc: role_doc,
        } => {
            let mut s = path(name, "role", Kind::Field);
            let args = coordinates_text(coordinates);
            s.signature.push_str(&args);
            s.detail.push_str(&args);
            s.typed(ty).documented(role_doc.as_ref())
        }
        Theory { name, members, .. } | Mixin { name, members, .. } => {
            let keyword = match &item.kind {
                Theory { .. } => "theory",
                _ => "mixin",
            };
            let mut s = ident(name, keyword, Kind::Class);
            if let Theory {
                extends: Some(base),
                ..
            } = &item.kind
            {
                s.signature.push_str(&format!(" extends {}", base.dotted()));
            }
            for member in members {
                s.children.push(match &member.node {
                    Member::Param {
                        param: p,
                        is_override,
                    } => param(p, member.span, "param").with_override(*is_override),
                    Member::Def { def, is_override } => {
                        definition(def, member.span).with_override(*is_override)
                    }
                    Member::Include(path) => {
                        Symbol::path(path, "include", Kind::Field, member.span)
                    }
                    Member::Where(predicate) => Symbol::new(
                        doc.source.slice(predicate.span).to_string(),
                        "where",
                        Kind::Field,
                        member.span,
                        predicate.span,
                    ),
                    Member::Assume(paths) | Member::Relax(paths) => Symbol::new(
                        paths
                            .iter()
                            .map(Path::dotted)
                            .collect::<Vec<_>>()
                            .join(", "),
                        if matches!(&member.node, Member::Relax(_)) {
                            "relax"
                        } else {
                            "assume"
                        },
                        Kind::Field,
                        member.span,
                        paths.first().map_or(member.span, |path| path.span),
                    ),
                });
            }
            if let Mixin { predictions, .. } = &item.kind {
                s.children.extend(
                    predictions
                        .iter()
                        .filter_map(|prediction| self::item(doc, prediction)),
                );
                s.children.sort_by_key(|child| child.span.start);
            }
            s
        }
        Def(def) => definition(def, span),
        Predict { name, arms, .. } | Rule { name, arms, .. } => {
            let mut s = ident(
                name,
                if matches!(item.kind, Predict { .. }) {
                    "predict"
                } else {
                    "rule"
                },
                Kind::Function,
            )
            .with_override(matches!(
                item.kind,
                Predict {
                    is_override: true,
                    ..
                }
            ));
            s.children
                .extend(arms.iter().filter(|arm| arm.span != span).map(arm_symbol));
            s
        }
        Fit(fit) => {
            let mut s = ident(&fit.name, "fit", Kind::Function);
            for clause in &fit.clauses {
                match &clause.node {
                    FitClause::Emit(emissions) => s.children.extend(emissions.iter().map(|emit| {
                        Symbol::ident(
                            &emit.label,
                            "emit",
                            Kind::Field,
                            emit.label.span.merge(emit.expr.span),
                        )
                    })),
                    FitClause::View(name, _) => {
                        s.children
                            .push(Symbol::ident(name, "view", Kind::Field, clause.span))
                    }
                    FitClause::Free(name, _) => {
                        s.children
                            .push(Symbol::ident(name, "free", Kind::Field, clause.span))
                    }
                    _ => {}
                }
            }
            s
        }
        Correlated { name, .. } => ident(name, "correlated", Kind::Constant),
        Condition { name, params, .. } => {
            let mut s = ident(name, "condition", Kind::Function);
            params_signature(&mut s, params);
            s
        }
        Claim { name, method, .. } | Compare { name, method, .. } => {
            let mut s = ident(
                name,
                if matches!(item.kind, Claim { .. }) {
                    "claim"
                } else {
                    "compare"
                },
                Kind::Function,
            );
            if let Some(method) = method {
                s.signature.push_str(&format!(" by {}", method.name.text));
            }
            s
        }
        Scope { name, entries } => {
            let mut s = path(name, "scope", Kind::Struct);
            s.children.extend(entries.iter().map(|entry| {
                match &entry.node {
                    ScopeEntry::Open { name, phenomenon } => {
                        Symbol::path(name, "open", Kind::Field, entry.span)
                            .documented(Some(phenomenon))
                    }
                    ScopeEntry::Obligation { target, .. } => {
                        Symbol::path(target, "obligation", Kind::Field, entry.span)
                    }
                    ScopeEntry::AuditBlock { name, .. } => {
                        Symbol::ident(name, "block", Kind::Field, entry.span)
                    }
                    ScopeEntry::Policy(policy) => {
                        let text = policy.text();
                        Symbol::new(text, "policy", Kind::Field, entry.span, entry.span)
                    }
                    ScopeEntry::Note { name, text } => name
                        .as_ref()
                        .map_or_else(
                            || {
                                Symbol::new(
                                    "note".into(),
                                    "note",
                                    Kind::Field,
                                    entry.span,
                                    entry.span,
                                )
                            },
                            |name| Symbol::path(name, "note", Kind::Field, entry.span),
                        )
                        .documented(Some(text)),
                }
            }));
            s
        }
        Audit {
            theory,
            scope,
            experiment,
        } => Symbol::new(
            experiment.as_ref().map_or_else(
                || format!("{} against {}", theory.dotted(), scope.dotted()),
                |e| e.name.text.clone(),
            ),
            "audit",
            Kind::Function,
            span,
            experiment.as_ref().map_or(theory.span, |e| e.name.span),
        ),
        Error => return None,
    };
    if symbol.doc.is_none()
        && let Some(comment) = preceding_comments(doc, span)
    {
        symbol.doc = Some(comment);
    }
    Some(symbol)
}

fn preceding_comments(doc: &Document, span: Span) -> Option<String> {
    let comments = &doc.module().comments;
    let before = comments.partition_point(|c| c.end <= span.start);
    let mut next = span.start as usize;
    let mut parts = Vec::new();
    for &comment in comments[..before].iter().rev() {
        let gap = &doc.source.text[comment.end as usize..next];
        let (line, _) = doc.source.line_col(comment.start);
        let (target_line, _) = doc.source.line_col(next as u32);
        if target_line != line + 1
            || !gap.trim().is_empty()
            || !doc.source.line_text(line).trim_start().starts_with("--")
        {
            break;
        }
        parts.push(doc.source.slice(comment).trim_start_matches('-').trim());
        next = comment.start as usize;
    }
    parts.reverse();
    (!parts.is_empty()).then(|| parts.join("\n"))
}

pub(super) fn outline(doc: &Document) -> Vec<Symbol> {
    let module = doc.module();
    let mut outline: Vec<_> =
        module
            .imports
            .iter()
            .map(|import| {
                let mut s = Symbol::path(&import.path, "import", Kind::Module, import.span);
                s.children.extend(import.items.iter().map(|item| {
                    Symbol::ident(item.local_name(), "import", Kind::Module, item.span)
                }));
                s
            })
            .collect();
    let mut groups = module.groups.iter().peekable();
    let mut items = module.items.iter().enumerate().peekable();
    while let Some((index, declaration)) = items.next() {
        if groups
            .peek()
            .is_some_and(|group| group.first == index && group.count == 0)
        {
            while let Some(group) = groups.next_if(|group| group.first == index && group.count == 0)
            {
                outline.push(group_symbol(doc, group, Vec::new()));
            }
        }
        if let Some(group) = groups.next_if(|group| group.first == index) {
            let children = std::iter::once(declaration)
                .chain(
                    items
                        .by_ref()
                        .take(group.count.saturating_sub(1))
                        .map(|(_, item)| item),
                )
                .filter_map(|declaration| item(doc, declaration))
                .collect();
            outline.push(group_symbol(doc, group, children));
            continue;
        }
        if let Some(mut symbol) = item(doc, declaration) {
            if matches!(declaration.kind, ItemKind::Theory { .. }) {
                while let Some((_, nested)) =
                    items.next_if(|(_, nested)| nested.span.end <= declaration.span.end)
                {
                    symbol.children.extend(item(doc, nested));
                }
                symbol.children.sort_by_key(|child| child.span.start);
            }
            outline.push(symbol);
        }
    }
    outline.extend(groups.map(|group| group_symbol(doc, group, Vec::new())));
    outline
}

fn group_symbol(doc: &Document, group: &DeclarationGroup, children: Vec<Symbol>) -> Symbol {
    let (detail, name) = group
        .header
        .split_once(' ')
        .unwrap_or((&group.header, &group.header));
    let start = group.span.start + detail.len() as u32;
    let header = doc.source.text[start as usize..group.span.end as usize]
        .split_once('{')
        .map_or("", |(header, _)| header);
    let left = (header.len() - header.trim_start().len()) as u32;
    let right = header.trim_end().len() as u32;
    let mut symbol = Symbol::new(
        name.into(),
        detail,
        Kind::Namespace,
        group.span,
        Span::new(group.span.file, start + left, start + right),
    );
    symbol.children = children;
    symbol
}

pub(super) fn find_symbol<'a>(doc: &'a Document, name: &str) -> Option<&'a Symbol> {
    doc.symbols().iter().find_map(|s| s.find(name))
}

pub(super) struct Word {
    pub text: String,
    pub span: Span,
    pub method: bool,
    pub unit: bool,
}

pub(super) fn word_at(doc: &Document, offset: u32) -> Option<Word> {
    let tokens = &doc.lexed().tokens;
    let end = tokens.partition_point(|t| t.span.start <= offset);
    let mut index = end.checked_sub(1)?;
    let is_word = |index: usize| {
        matches!(tokens[index].kind, TokenKind::Ident | TokenKind::Kw(_))
            || doc.source.slice(tokens[index].span) == "1"
    };
    if !is_word(index)
        && index > 0
        && tokens[index - 1].span.end == offset
        && tokens[index].kind != TokenKind::Dot
    {
        index -= 1;
    }
    if index > 0 && tokens[index].kind == TokenKind::Dot && tokens[index - 1].span.end == offset {
        index -= 1;
    }
    if !is_word(index) || offset > tokens[index].span.end {
        return None;
    }
    let mut start = index;
    let mut end = index;
    while start >= 2
        && tokens[start - 1].kind == TokenKind::Dot
        && !tokens[start].newline_before
        && !tokens[start - 1].newline_before
        && is_word(start - 2)
    {
        start -= 2;
    }
    while end + 2 < tokens.len()
        && tokens[end + 1].kind == TokenKind::Dot
        && !tokens[end + 1].newline_before
        && !tokens[end + 2].newline_before
        && is_word(end + 2)
    {
        end += 2;
    }
    let text = tokens[start..=end]
        .iter()
        .filter(|token| token.kind != TokenKind::Dot)
        .map(|token| match doc.source.slice(token.span) {
            "∞" => "inf",
            text => text,
        })
        .collect::<Vec<_>>()
        .join(".");
    let previous = start.checked_sub(1).map(|i| tokens[i].kind);
    let mut unit_start = start;
    while unit_start >= 2
        && matches!(
            tokens[unit_start - 1].kind,
            TokenKind::Star | TokenKind::Slash
        )
        && (is_word(unit_start - 2) || tokens[unit_start - 2].kind == TokenKind::Number)
    {
        unit_start -= 2;
    }
    let unit_prefix = unit_start.checked_sub(1).map(|i| tokens[i].kind);
    Some(Word {
        text,
        span: tokens[start].span.merge(tokens[end].span),
        method: previous == Some(TokenKind::Kw(Kw::By)),
        unit: !tokens[unit_start].newline_before
            && matches!(
                unit_prefix,
                Some(TokenKind::Colon | TokenKind::Number | TokenKind::RBracket)
            ),
    })
}

pub(super) fn assumption_help(name: &str) -> Option<String> {
    use AssumptionKind::*;
    let kind = match name {
        "PhysicalOntology" => PhysicalOntology,
        "RegimeApproximation" => RegimeApproximation,
        "NumericalApproximation" => NumericalApproximation,
        "CalibrationAndInstrument" => CalibrationAndInstrument,
        "StatisticalModel" => StatisticalModel,
        "MathematicalPremise" => MathematicalPremise,
        _ => return None,
    };
    Some(format!(
        "`{name}` — assumption kind\n\n{}",
        assumption_description(kind)
    ))
}

fn assumption_description(kind: AssumptionKind) -> &'static str {
    match kind {
        AssumptionKind::PhysicalOntology => {
            "A premise about the entities or physical laws a model assumes."
        }
        AssumptionKind::RegimeApproximation => {
            "A premise that restricts a calculation to a regime or approximation."
        }
        AssumptionKind::NumericalApproximation => {
            "A premise that a numerical method, such as quadrature, a surrogate, or a truncated series, stays within a stated error bound."
        }
        AssumptionKind::CalibrationAndInstrument => {
            "A premise about how an instrument or calibration connects readings to a quantity."
        }
        AssumptionKind::StatisticalModel => {
            "A premise about how data, noise, or uncertainties are modelled."
        }
        AssumptionKind::MathematicalPremise => {
            "A mathematical hypothesis used to establish a result."
        }
        AssumptionKind::ParameterDomain => {
            "A parameter range a comparison's verdict is quantified over."
        }
    }
}
