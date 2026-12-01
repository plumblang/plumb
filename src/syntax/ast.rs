use crate::syntax::span::{Span, Spanned};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Module {
    pub groups: Vec<DeclarationGroup>,
    pub imports: Vec<Import>,
    pub items: Vec<Item>,
    pub comments: Vec<Span>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct DeclarationGroup {
    pub header: String,
    pub span: Span,
    pub first: usize,
    pub count: usize,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Import {
    pub path: Path,
    pub items: Vec<ImportItem>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ImportItem {
    pub name: Ident,
    pub alias: Option<Ident>,
    pub span: Span,
}

impl ImportItem {
    pub fn local_name(&self) -> &Ident {
        self.alias.as_ref().unwrap_or(&self.name)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ident {
    pub text: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Path {
    pub segments: Vec<Ident>,
    pub span: Span,
}

impl Path {
    pub(crate) fn named(text: &str, span: Span) -> Self {
        Self {
            segments: text
                .split('.')
                .map(|s| Ident {
                    text: s.into(),
                    span,
                })
                .collect(),
            span,
        }
    }

    pub fn dotted(&self) -> String {
        self.segments
            .iter()
            .map(|s| s.text.as_str())
            .collect::<Vec<_>>()
            .join(".")
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StrLit {
    pub value: String,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Decimal {
    pub scientific: Option<Box<str>>,
    pub digits: String,
    pub exp10: i32,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Item {
    pub kind: ItemKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ItemKind {
    Assumption {
        name: Path,
        kind: Ident,
        statement: Option<StrLit>,
        discharge: Option<Box<Discharge>>,
    },
    Artifact {
        name: Ident,
        ty: Type,
        pins: Vec<Spanned<Pin>>,
    },
    Table {
        name: Ident,
        columns: Vec<Ident>,
        rows: Vec<Row>,
    },
    Nuisance {
        name: Ident,
        ty: Type,
        prior: Expr,
        assuming: Vec<Path>,
    },
    Convention {
        name: Ident,
        ty: Type,
        value: Expr,
        authority: Option<StrLit>,
    },
    Bounded {
        name: Ident,
        bound: Expr,
        assuming: Vec<Path>,
    },
    Observable {
        layer: Layer,
        name: Ident,
        ty: Type,
        stages: Vec<Spanned<Stage>>,
        reading: Option<Box<GaussianReading>>,
    },
    Role {
        name: Path,
        ty: Type,
        doc: Option<StrLit>,
    },
    Theory {
        name: Ident,
        extends: Option<Path>,
        members: Vec<Spanned<Member>>,
    },
    Def(Def),
    Predict {
        name: Ident,
        theory: Path,
        targets: Vec<Path>,
        grants: AssumptionClause,
        arms: Vec<Arm>,
    },
    Rule {
        name: Ident,
        inputs: Vec<Path>,
        targets: Vec<Path>,
        requires: AssumptionClause,
        grants: AssumptionClause,
        arms: Vec<Arm>,
    },
    Condition {
        name: Ident,
        params: Vec<Param>,
        body: Prop,
    },
    Claim {
        name: Ident,
        goal: Goal,
        judges: Vec<Spanned<Judge>>,
        method: Method,
    },
    Compare {
        name: Ident,
        observed: Vec<Path>,
        model: Expr,
        judges: Vec<Spanned<Judge>>,
        method: Method,
    },
    Scope {
        name: Path,
        entries: Vec<Spanned<ScopeEntry>>,
    },
    Audit {
        theory: Path,
        scope: Path,
    },
    Error,
}

/// An optional list of assumptions, with the span of its keyword and paths.
pub type AssumptionClause = Option<Spanned<Vec<Path>>>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Layer {
    Measurement,
    Inference,
    Prediction,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Pin {
    From(StrLit),
    Axes(Path),
    Rows(u64),
    Includes(Vec<Path>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Row {
    pub label: Ident,
    pub cells: Vec<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GaussianReading {
    pub center: Expr,
    pub sigma: Expr,
    pub unit: Option<UnitExpr>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Stage {
    Value(Expr),
    Transform {
        var: Ident,
        body: Expr,
    },
    Shared {
        nuisance: Path,
        along: Expr,
    },
    Bounded {
        name: Ident,
        bound: Expr,
        along: Expr,
    },
    Noise {
        model: Expr,
        assuming: Vec<Path>,
    },
    Select {
        mode: SelectMode,
        predicate: Expr,
    },
    Conditioned {
        on: Ident,
        requires: Vec<Path>,
        valid_when: Option<Expr>,
    },
    DerivedFrom(Vec<Path>),
    Assuming(Vec<Path>),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SelectMode {
    MaskCovariate,
    Censor,
    TruncateObserved,
    TruncateLatent,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Member {
    Param(Param),
    Assume(Vec<Path>),
    Def(Def),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Param {
    pub name: Ident,
    pub ty: Type,
    /// Default box `in [lo, hi]` of a theory parameter.
    pub bounds: Option<(Expr, Expr)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Def {
    pub name: Ident,
    pub params: Vec<Param>,
    pub ty: Option<Type>,
    pub body: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Arm {
    /// The role the arm produces: one of its bridge's or reduction's targets.
    pub label: Path,
    pub binders: Vec<Ident>,
    pub body: Expr,
    pub span: Span,
}

impl Arm {
    /// The last segment of the arm's role, the name sibling arms call it by.
    pub fn leaf(&self) -> &str {
        role_leaf(self.label.segments.last().map_or("", |s| s.text.as_str()))
    }
}

/// The last dot-separated segment of a role path.
pub fn role_leaf(role: &str) -> &str {
    role.rsplit('.').next().unwrap_or(role)
}

/// First segment of a reference the resolver bound to a role in scope of an arm body.
pub const ROLE_REF: &str = "@role";

impl Path {
    /// The canonical role key when the resolver bound this reference to a role in scope.
    pub fn role_ref(&self) -> Option<&str> {
        match self.segments.as_slice() {
            [marker, key] if marker.text == ROLE_REF => Some(&key.text),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Judge {
    At(Vec<Binding>),
    Witness(Vec<Binding>),
    Accept(Expr),
    Assuming(Vec<Path>),
    Expect {
        class: Ident,
        detail: Option<Ident>,
        by: Vec<Path>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Binding {
    pub name: Ident,
    pub value: BindingValue,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum BindingValue {
    Exact(Expr),
    Interval { lo: Expr, hi: Expr },
}

impl BindingValue {
    pub fn exprs(&self) -> Vec<&Expr> {
        match self {
            Self::Exact(expr) => vec![expr],
            Self::Interval { lo, hi } => vec![lo, hi],
        }
    }

    pub fn exact(&self) -> Option<&Expr> {
        match self {
            Self::Exact(expr) => Some(expr),
            Self::Interval { .. } => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Method {
    pub name: Ident,
    pub arg: Option<MethodArg>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Discharge {
    pub states: Prop,
    pub claim: Path,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum MethodArg {
    Lake {
        theorem: Path,
        project: StrLit,
        module: Path,
    },
    Path(Path),
    Str(StrLit),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ScopeEntry {
    AuditBlock {
        name: Ident,
        observed: Vec<Path>,
        accept: Vec<Expr>,
        after: Vec<Path>,
    },
    Obligation {
        target: Path,
        after: Vec<Path>,
    },
    Open {
        name: Path,
        phenomenon: StrLit,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Goal {
    Relation {
        subject: Expr,
        verb: Verb,
        condition: Expr,
    },
    Prop(Prop),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Verb {
    Supports,
    Conflicts,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Prop {
    Forall {
        var: Ident,
        domain: Domain,
        body: Box<Prop>,
    },
    Exists {
        var: Ident,
        domain: Domain,
        body: Box<Prop>,
    },
    Limit {
        var: Ident,
        to: Expr,
        lhs: Expr,
        rhs: Expr,
    },
    Invariant {
        target: Path,
        vars: Vec<Ident>,
        images: Vec<Expr>,
    },
    Holds(Expr),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Domain {
    Interval {
        lo: Expr,
        lo_closed: bool,
        hi: Expr,
        hi_closed: bool,
    },
    Family(Path),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExprKind {
    Number(Decimal),
    Quantity {
        value: Decimal,
        unit: UnitExpr,
    },
    Str(String),
    Name(Path),
    Unary {
        op: UnOp,
        operand: Box<Expr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
    Chain {
        first: Box<Expr>,
        links: Vec<(CmpOp, Expr)>,
    },
    Call {
        callee: Path,
        args: Vec<Arg>,
    },
    Fold {
        op: Path,
        var: Ident,
        over: Box<Expr>,
        body: Box<Expr>,
    },
    Index {
        base: Box<Expr>,
        column: StrLit,
    },
    Error,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Arg {
    pub name: Option<Ident>,
    pub value: Expr,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Pow,
    And,
    Or,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum CmpOp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Type {
    Named {
        name: Ident,
        args: Vec<TypeArg>,
        span: Span,
    },
    Unit(UnitExpr),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TypeArg {
    Name(Path),
    Unit(UnitExpr),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnitExpr {
    pub factors: Vec<(Ident, i8)>,
    pub span: Span,
}
