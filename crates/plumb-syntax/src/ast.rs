use crate::span::{Span, Spanned};
use plumb_domain::{ArtifactProvenance, AssumptionKind, ProvenanceFile};
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Module {
    /// A standalone study has no declarations in the referee's namespace.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub study: Option<Box<Study>>,
    pub groups: Vec<DeclarationGroup>,
    pub imports: Vec<Import>,
    pub items: Vec<Item>,
    pub comments: Vec<Span>,
    /// Recorded before selective imports, lowering or specialization can discard expressions.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub holes: Vec<Span>,
    /// First use of each additional unit, for callers parsing and resolving separately.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub unit_uses: Vec<Ident>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Study {
    pub name: Ident,
    pub entries: Vec<Spanned<StudyEntry>>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum StudyEntry {
    Datasets(Vec<StrLit>),
    Source {
        name: Ident,
        pin: StrLit,
    },
    Fit {
        name: Ident,
        source: Ident,
        datasets: Vec<StrLit>,
    },
    Identity {
        key: Path,
        datasets: Vec<StrLit>,
    },
    Reviewed(Path),
    Forecast(Box<ForecastPlan>),
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ForecastPlan {
    pub role: Path,
    pub minus: Option<Path>,
    pub scope: Path,
    pub clauses: Vec<Spanned<ForecastClause>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ForecastClause {
    Null(Ident),
    Alternative(Ident),
    Unit(StrLit),
    Sample {
        release: StrLit,
        datasets: Vec<StrLit>,
    },
    Selection(StrLit),
    Row {
        label: StrLit,
        weight: String,
    },
    Constraint {
        label: StrLit,
        coefficients: Vec<String>,
        target: String,
        multiplier: Option<String>,
    },
    Bias(String),
    Effect {
        label: StrLit,
        bound: String,
        responses: Vec<String>,
    },
    Gaussian {
        correlation: Correlation,
        sigma: String,
        repeats: String,
    },
    Test {
        size: String,
        power: String,
    },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Correlation {
    Independent,
    Arbitrary,
    Matrix(Vec<Vec<String>>),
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
    // Resolved declaration keys may share a spelling with a lexical binder.
    #[serde(skip)]
    pub declaration: bool,
    pub segments: Vec<Ident>,
    pub span: Span,
}

impl Path {
    pub fn named(text: &str, span: Span) -> Self {
        Self {
            declaration: false,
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

/// Resolved builtins use a key outside the declaration namespace.
pub(crate) const BUILTIN_PREFIX: &str = "@builtin:";

/// The largest `chebyshev(n, x)` degree, checked at elaboration and again by the evaluator.
pub const MAX_CHEBYSHEV_DEGREE: usize = 64;

pub const MATH_BUILTINS: &[&str] = &[
    "abs",
    "sin",
    "cos",
    "tan",
    "sinh",
    "cosh",
    "tanh",
    "atan",
    "asin",
    "acos",
    "sqrt",
    "exp",
    "ln",
    "log10",
    "min",
    "max",
    "mod",
    "chebyshev",
    "dot",
    "len",
    "matvec",
    "transpose",
    "interp_linear",
    "interp_monotone",
];

impl Path {
    pub fn display_name(&self) -> String {
        self.builtin_ref()
            .map_or_else(|| self.dotted(), str::to_owned)
    }

    pub fn builtin_ref(&self) -> Option<&str> {
        let [name] = self.segments.as_slice() else {
            return None;
        };
        name.text.strip_prefix(BUILTIN_PREFIX)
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
        kind: Spanned<AssumptionKind>,
        statement: Option<StrLit>,
        states: Option<Box<Prop>>,
    },
    Catalogue {
        name: Ident,
        statement: StrLit,
    },
    Release {
        name: Ident,
        statement: StrLit,
        objects: Option<Path>,
        covariance: Option<Path>,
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
    Unit {
        symbol: Ident,
        signature: Option<UnitSignature>,
        scale: Option<Expr>,
        authority: StrLit,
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
        coordinates: Vec<Coordinate>,
        ty: Type,
        doc: Option<StrLit>,
    },
    AssumptionBundle {
        name: Path,
        assumptions: Vec<Path>,
    },
    Mixin {
        name: Ident,
        members: Vec<Spanned<Member>>,
        predictions: Vec<Item>,
    },
    Theory {
        name: Ident,
        extends: Option<Path>,
        members: Vec<Spanned<Member>>,
    },
    Def(Def),
    Predict {
        is_override: bool,
        name: Ident,
        theory: Path,
        targets: Vec<Path>,
        grants: AssumptionClause,
        arms: Vec<Arm>,
    },
    Fit(Box<FitDecl>),
    Correlated {
        name: Ident,
        pair: [Path; 2],
        cov: Expr,
        assuming: Vec<Path>,
    },
    Rule {
        name: Ident,
        inputs: Vec<Path>,
        targets: Vec<Path>,
        requires: AssumptionClause,
        grants: AssumptionClause,
        valid_when: Vec<Expr>,
        arms: Vec<Arm>,
    },
    Condition {
        name: Ident,
        params: Vec<Param>,
        body: Prop,
    },
    /// Without a goal, the claim proves what its one discharged premise `states`.
    Claim {
        name: Ident,
        goal: Option<Goal>,
        discharges: Box<[Path]>,
        judges: Vec<Spanned<Judge>>,
        method: Option<Method>,
    },
    Compare {
        name: Ident,
        observed: Vec<Path>,
        model: Expr,
        judges: Vec<Spanned<Judge>>,
        method: Option<Method>,
    },
    Scope {
        name: Path,
        entries: Vec<Spanned<ScopeEntry>>,
    },
    Audit {
        theory: Path,
        scope: Path,
        experiment: Option<Experiment>,
    },
    Error,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Experiment {
    pub name: Ident,
    pub clauses: Vec<Spanned<ExperimentClause>>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ExperimentClause {
    Fix(Ident, Box<Expr>),
    Free(Ident),
    Witness { path: StrLit, sha256: StrLit },
    Published(Ident),
}

/// An optional list of assumptions, with the span of its keyword and paths.
pub type AssumptionClause = Option<Spanned<Vec<Path>>>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Layer {
    Measurement,
    Inference,
    Prediction,
}

impl Layer {
    pub fn keyword(self) -> &'static str {
        match self {
            Self::Measurement => "measurement",
            Self::Inference => "inference",
            Self::Prediction => "benchmark",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Pin {
    From(StrLit),
    Producer(ProvenanceFile),
    Input(ProvenanceFile),
    Axes(Vec<Path>),
    Coordinates(Vec<Coordinate>),
    Release(Path),
    Delimiter(StrLit),
    Layout(Ident),
    Labels(Vec<StrLit>),
    Objects(StrLit),
    Hdu(HduPin),
    Rows(u64),
    Includes(Vec<Path>),
}

impl Pin {
    pub fn supplied_file(&self) -> Option<&ProvenanceFile> {
        match self {
            Self::Producer(file) | Self::Input(file) if file.supplied => Some(file),
            _ => None,
        }
    }
}

pub(crate) fn artifact_provenance(
    pins: &[Spanned<Pin>],
) -> Result<Option<ArtifactProvenance>, String> {
    let mut script = None;
    let mut inputs = Vec::new();
    let mut output = None;
    for pin in pins {
        match &pin.node {
            Pin::Producer(file) => {
                if script.replace(file).is_some() {
                    return Err("duplicate producer pin".into());
                }
            }
            Pin::Input(file) => inputs.push(file.clone()),
            Pin::From(path) => output = Some(&path.value),
            _ => {}
        }
    }
    let Some(script) = script else {
        return if inputs.is_empty() {
            Ok(None)
        } else {
            Err("raw inputs need a producer".into())
        };
    };
    let output = output.ok_or("a reduced artifact needs a `from` path")?;
    let record = ArtifactProvenance {
        script: script.clone(),
        inputs,
    };
    record.validate()?;
    if record.files().any(|file| &file.path == output) {
        return Err("a reduced file cannot supply its own provenance".into());
    }
    Ok(Some(record))
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Coordinate {
    pub name: Ident,
    pub role: Path,
    /// Only an Axes declaration can rename a raw key.
    pub source: Option<StrLit>,
}

impl Coordinate {
    pub fn source_key(&self) -> &str {
        self.source.as_ref().map_or(&self.name.text, |s| &s.value)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum HduPin {
    Index(u64),
    Name(StrLit),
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

pub const VALIDITY_LOCALS: [&str; 2] = ["predicted", "fiducial"];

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
    NoNoise(Vec<Path>),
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
    /// Under audit, replaces `target` when the candidate does not satisfy one of `unless`.
    Supersedes {
        target: Path,
        unless: Vec<Path>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum SelectMode {
    MaskCovariate,
    ModelCoordinate,
    Censor,
    TruncateObserved,
    TruncateLatent,
}

impl SelectMode {
    pub fn predicate_locals(self) -> &'static [&'static str] {
        match self {
            Self::MaskCovariate | Self::ModelCoordinate => &[],
            Self::Censor | Self::TruncateObserved | Self::TruncateLatent => &["x"],
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum Member {
    Param { param: Param, is_override: bool },
    Assume(Vec<Path>),
    Relax(Vec<Path>),
    Include(Path),
    Where(Box<Expr>),
    Def { def: Def, is_override: bool },
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Param {
    pub name: Ident,
    pub ty: Type,
    /// The multipole binder of a backend binding `param name(var in range(lo, hi))`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub axis: Option<Box<Axis>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub backend: Option<Box<Expr>>,
    /// Default box `in [lo, hi]` of a theory parameter.
    pub bounds: Option<(Expr, Expr)>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Axis {
    pub var: Ident,
    pub range: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FixedInput {
    pub source: Path,
    pub premise: Path,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Def {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub fixed: Option<Box<FixedInput>>,
    pub name: Ident,
    pub params: Vec<Param>,
    pub ty: Option<Type>,
    pub guard: Option<Expr>,
    pub body: Expr,
}

impl Def {
    pub fn expressions(&self) -> impl DoubleEndedIterator<Item = &Expr> {
        self.guard.iter().chain(std::iter::once(&self.body))
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Arm {
    /// The role the arm produces: one of its bridge's or reduction's targets.
    pub label: Path,
    pub binders: Vec<Ident>,
    pub body: Expr,
    /// Bounded systematics a theory's prediction carries: `shared <bounded> along <weight>`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub shared: Vec<SharedShift>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct SharedShift {
    pub systematic: Path,
    pub along: Expr,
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
pub enum MethodArg {
    Lake {
        theorem: Path,
        project: StrLit,
        module: Path,
        refute: bool,
    },
    LeanRefute(StrLit),
    Str(StrLit),
}

impl MethodArg {
    pub fn is_refutation(&self) -> bool {
        matches!(self, Self::LeanRefute(_) | Self::Lake { refute: true, .. })
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ScopePolicy {
    Backend(String),
    Baseline(Path),
    Allow(Vec<Path>),
    FreeParameters(usize),
    Price(usize),
    Alpha(String),
    QDmap(String),
    ShareWitness(Vec<Path>),
}

impl ScopePolicy {
    pub fn text(&self) -> String {
        match self {
            Self::Backend(name) => format!("backend {name}"),
            Self::Baseline(path) => format!("baseline {}", path.dotted()),
            Self::Allow(paths) => format!(
                "allow {}",
                paths
                    .iter()
                    .map(Path::dotted)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::FreeParameters(n) => format!("limit free_parameters <= {n}"),
            Self::Price(n) => format!("limit price <= {n}"),
            Self::Alpha(value) => format!("alpha {value}"),
            Self::QDmap(value) => format!("accept q_dmap <= {value}"),
            Self::ShareWitness(paths) => format!(
                "share witness with {}",
                paths
                    .iter()
                    .map(Path::dotted)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReplacementBudget {
    pub observed: Vec<Path>,
    pub accept: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OpenResponse {
    pub kind: plumb_domain::goals::ResponseKind,
    pub inputs: Vec<Path>,
    pub output: Path,
    pub requires: Vec<Path>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum ScopeEntry {
    Policy(ScopePolicy),
    AuditBlock {
        name: Ident,
        observed: Vec<Path>,
        accept: Vec<Expr>,
        replacements: Vec<ReplacementBudget>,
        after: Vec<Path>,
    },
    Obligation {
        target: Path,
        after: Vec<Path>,
    },
    Open {
        name: Path,
        #[serde(default, skip_serializing_if = "Option::is_none")]
        response: Option<Box<OpenResponse>>,
        phenomenon: StrLit,
    },
    Note {
        name: Option<Path>,
        text: StrLit,
    },
}

pub fn is_alpha_cut(expr: &Expr) -> bool {
    let ExprKind::Chain { first, links } = &expr.kind else {
        return false;
    };
    matches!(&first.kind, ExprKind::Name(p) if p.dotted() == "chi2")
        && matches!(links.as_slice(), [(CmpOp::Le, Expr { kind: ExprKind::Name(p), .. })] if p.dotted() == "alpha")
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
    Ode(Box<Ode>),
    Holds(Expr),
}

/// `ode t in [t0, t1] { y' = F from y0 within d0 approx yhat, ... } residual <= eps, error <= delta`:
/// the surrogates satisfy the system to within `eps`, and every solution from `|y(t0) - y0| <= d0`
/// stays within `delta` of them on the whole interval. The piecewise form declares the system once,
/// `{ y' = F from y0, ... }`, and supplies the surrogates in contiguous pieces
/// `on [a, b] { y approx yhat, ... } residual <= eps, error <= delta`. A surrogate may carry its own
/// `residual <= eps, error <= delta`, which states of different dimensions need.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Ode {
    pub var: Ident,
    pub domain: Domain,
    pub equations: Vec<OdeEquation>,
    /// One piece without `on` holds inline surrogates; otherwise one piece per `on` clause.
    pub pieces: Vec<OdePiece>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OdeEquation {
    pub state: Ident,
    pub rhs: Expr,
    pub initial: Expr,
    pub within: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OdePiece {
    pub on: Option<OdeSpan>,
    pub surrogates: Vec<OdeSurrogate>,
    pub bounds: Option<OdeBounds>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OdeSpan {
    pub lo: Expr,
    pub hi: Expr,
    /// The `on` keyword.
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OdeSurrogate {
    pub state: Ident,
    pub value: Expr,
    pub bounds: Option<OdeBounds>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct OdeBounds {
    pub residual: Expr,
    pub error: Expr,
}

impl Ode {
    /// Calls `f` with every expression and the names it binds beyond `locals`: the bounds,
    /// tolerances, piece ends and initial values see none, a surrogate sees the independent
    /// variable, and a right-hand side also sees the states.
    pub fn exprs<'e>(&'e self, mut f: impl FnMut(&'e Expr, &[&'e str])) {
        if let Domain::Interval { lo, hi, .. } = &self.domain {
            f(lo, &[]);
            f(hi, &[]);
        }
        let var = [self.var.text.as_str()];
        let mut states = vec![self.var.text.as_str()];
        states.extend(self.equations.iter().map(|eq| eq.state.text.as_str()));
        for eq in &self.equations {
            f(&eq.initial, &[]);
            if let Some(within) = &eq.within {
                f(within, &[]);
            }
            f(&eq.rhs, &states);
        }
        for piece in &self.pieces {
            if let Some(on) = &piece.on {
                f(&on.lo, &[]);
                f(&on.hi, &[]);
            }
            for surrogate in &piece.surrogates {
                f(&surrogate.value, &var);
                if let Some(bounds) = &surrogate.bounds {
                    f(&bounds.residual, &[]);
                    f(&bounds.error, &[]);
                }
            }
            if let Some(bounds) = &piece.bounds {
                f(&bounds.residual, &[]);
                f(&bounds.error, &[]);
            }
        }
    }

    /// Mutable access to every expression, in the order of [`Ode::exprs`].
    pub fn exprs_mut(&mut self, mut f: impl FnMut(&mut Expr)) {
        if let Domain::Interval { lo, hi, .. } = &mut self.domain {
            f(lo);
            f(hi);
        }
        for eq in &mut self.equations {
            f(&mut eq.initial);
            if let Some(within) = &mut eq.within {
                f(within);
            }
            f(&mut eq.rhs);
        }
        for piece in &mut self.pieces {
            if let Some(on) = &mut piece.on {
                f(&mut on.lo);
                f(&mut on.hi);
            }
            for surrogate in &mut piece.surrogates {
                f(&mut surrogate.value);
                if let Some(bounds) = &mut surrogate.bounds {
                    f(&mut bounds.residual);
                    f(&mut bounds.error);
                }
            }
            if let Some(bounds) = &mut piece.bounds {
                f(&mut bounds.residual);
                f(&mut bounds.error);
            }
        }
    }

    /// Each piece's bounds for `state`: its own, else the piece's.
    pub fn bounds<'o>(piece: &'o OdePiece, surrogate: &'o OdeSurrogate) -> Option<&'o OdeBounds> {
        surrogate.bounds.as_ref().or(piece.bounds.as_ref())
    }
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
    /// The token span stays precise even when parentheses widen the expression span.
    Hole(Span),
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
    Deriv {
        var: Path,
        body: Box<Expr>,
    },
    If {
        guard: Box<Expr>,
        yes: Box<Expr>,
        no: Box<Expr>,
    },
    Let {
        var: Ident,
        value: Box<Expr>,
        body: Box<Expr>,
    },
    Fold {
        op: Path,
        var: Ident,
        over: Box<Expr>,
        body: Box<Expr>,
    },
    Array(Vec<Expr>),
    Subscript {
        base: Box<Expr>,
        index: Box<Expr>,
    },
    Lookup {
        var: Ident,
        table: Box<Expr>,
        predicate: Box<Expr>,
        body: Box<Expr>,
    },
    RowIndex {
        table: Box<Expr>,
        index: Box<Expr>,
    },
    Index {
        base: Box<Expr>,
        column: StrLit,
    },
    Error,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct FitDecl {
    pub name: Ident,
    pub observed: Vec<Path>,
    pub linear: bool,
    pub model: Path,
    pub offset: Option<Expr>,
    pub binder: Option<Ident>,
    pub clauses: Vec<Spanned<FitClause>>,
    pub judges: Vec<Spanned<Judge>>,
    pub method: Method,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum FitClause {
    Pin(Vec<Ident>, Path),
    Free(Ident, Option<(Expr, Expr)>),
    Valid(Ident, (Expr, Expr)),
    Defect(Expr),
    Projected {
        basis: Path,
        rounding: Option<Expr>,
        discard_contrasts: bool,
    },
    Emit(Vec<Emission>),
    View(Ident, Vec<Ident>),
}
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Emission {
    pub label: Ident,
    pub role: Path,
    pub expr: Expr,
}

impl FitDecl {
    pub fn observations_with_pins(&self) -> impl Iterator<Item = &Path> {
        self.observed
            .iter()
            .chain(self.clauses.iter().filter_map(|c| match &c.node {
                FitClause::Pin(_, path) => Some(path),
                _ => None,
            }))
    }

    pub fn emissions(&self) -> impl Iterator<Item = &Emission> {
        self.clauses
            .iter()
            .filter_map(|c| match &c.node {
                FitClause::Emit(items) => Some(items.as_slice()),
                _ => None,
            })
            .flatten()
    }

    /// The offset is evaluated outside the fitted coordinate's scope. Each view reads
    /// only its own emissions, but every view uses the same fitted inputs and offset.
    pub fn output_expressions<'a>(
        &'a self,
        member: Option<&'a str>,
    ) -> impl Iterator<Item = (&'a Expr, Option<&'a str>)> {
        let view = self.clauses.iter().find_map(|clause| match &clause.node {
            FitClause::View(id, labels) if Some(id.text.as_str()) == member => Some(labels),
            _ => None,
        });
        let emissions = self.emissions().filter(move |e| {
            member.is_none_or(|name| e.label.text == name)
                || view.is_some_and(|labels| labels.iter().any(|id| id.text == e.label.text))
        });
        self.offset
            .iter()
            .map(|expr| (expr, None))
            .chain(emissions.map(|e| (&e.expr, Some(self.parameter_name()))))
    }

    pub fn parameter_name(&self) -> &str {
        self.binder.as_ref().map_or("q", |id| &id.text)
    }
    pub fn exports(&self, label: &str) -> bool {
        self.emissions().any(|e| e.label.text == label)
            || self
                .clauses
                .iter()
                .any(|c| matches!(&c.node,FitClause::View(v,_) if v.text==label))
    }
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

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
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

impl Type {
    pub fn is_function(&self) -> bool {
        matches!(self, Self::Named { name, .. } if name.text == "Function")
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TypeArg {
    Name(Path),
    Unit(UnitExpr),
    Scaled(ScaledUnit),
}

/// A data column's printed scale: `1e-8 erg/cm^2/s`, or `1e-9 Dimensionless` when `unit` is `None`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ScaledUnit {
    pub scale: Decimal,
    pub unit: Option<UnitExpr>,
    pub span: Span,
}

impl TypeArg {
    pub fn span(&self) -> Span {
        match self {
            TypeArg::Name(path) => path.span,
            TypeArg::Unit(unit) => unit.span,
            TypeArg::Scaled(scaled) => scaled.span,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnitSignature {
    pub name: StrLit,
    pub dimension: UnitExpr,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnitExpr {
    pub factors: Vec<(Ident, i8)>,
    pub span: Span,
}

pub fn prop_exprs<'e>(
    prop: &'e Prop,
    locals: &mut Vec<&'e str>,
    f: &mut impl FnMut(&'e Expr, &[&'e str]),
) {
    match prop {
        Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => {
            if let Domain::Interval { lo, hi, .. } = domain {
                f(lo, locals);
                f(hi, locals);
            }
            locals.push(&var.text);
            prop_exprs(body, locals, f);
            locals.pop();
        }
        Prop::Limit { var, to, lhs, rhs } => {
            f(to, locals);
            locals.push(&var.text);
            f(lhs, locals);
            f(rhs, locals);
            locals.pop();
        }
        Prop::Invariant { vars, images, .. } => {
            let depth = locals.len();
            locals.extend(vars.iter().map(|v| v.text.as_str()));
            for image in images {
                f(image, locals);
            }
            locals.truncate(depth);
        }
        Prop::Ode(ode) => ode.exprs(|e, bound| {
            let depth = locals.len();
            locals.extend(bound);
            f(e, locals);
            locals.truncate(depth);
        }),
        Prop::Holds(e) => f(e, locals),
    }
}

pub fn visit_names<'e>(expr: &'e Expr, f: &mut impl FnMut(&'e Path)) {
    free_names(expr, &mut Vec::new(), &mut |path, _| f(path));
}

/// Calls `f` with every name in `e` not bound by `locals`, plus any selected table column.
pub fn free_names<'e>(
    e: &'e Expr,
    locals: &mut Vec<&'e str>,
    f: &mut impl FnMut(&'e Path, Option<&'e str>),
) {
    expression_names(e, locals, false, &mut |path, usage| f(path, usage.column()));
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NameUse<'e> {
    FoldSource,
    FoldShape,
    Value,
    Call,
    TableColumn(&'e str),
    InterpolationCoordinate(&'e str),
    InterpolationColumn(&'e str),
}

impl<'e> NameUse<'e> {
    pub fn column(&self) -> Option<&'e str> {
        match self {
            Self::TableColumn(column)
            | Self::InterpolationCoordinate(column)
            | Self::InterpolationColumn(column) => Some(column),
            Self::Value | Self::Call | Self::FoldSource | Self::FoldShape => None,
        }
    }
}

pub fn expression_names<'e: 'l, 'l>(
    e: &'e Expr,
    locals: &mut Vec<&'l str>,
    include_bound_calls: bool,
    f: &mut impl FnMut(&'e Path, NameUse<'e>),
) {
    walk_expression_names(e, locals, include_bound_calls, None, f);
}

pub(crate) fn data_names<'e>(
    e: &'e Expr,
    locals: &mut Vec<&'e str>,
    builtin_len: &impl Fn(&Path) -> bool,
    f: &mut impl FnMut(&'e Path, Option<&'e str>),
) {
    walk_expression_names(e, locals, false, Some(builtin_len), &mut |path, usage| {
        if usage != NameUse::FoldShape {
            f(path, usage.column());
        }
    });
}

pub fn row_columns<'e>(
    binder: &str,
    exprs: impl IntoIterator<Item = &'e Expr>,
) -> std::collections::BTreeSet<&'e str> {
    let mut columns = std::collections::BTreeSet::new();
    for expr in exprs {
        free_names(expr, &mut Vec::new(), &mut |path, column| {
            if let Some(column) = column
                && matches!(path.segments.as_slice(), [name] if name.text == binder)
            {
                columns.insert(column);
            }
        });
    }
    columns
}

pub fn proposition_names<'e>(
    prop: &'e Prop,
    locals: &mut Vec<&'e str>,
    data_only: Option<&dyn Fn(&Path) -> bool>,
    name: &mut dyn FnMut(&'e Path, NameUse<'e>),
) {
    let expr =
        |e: &'e Expr, locals: &mut Vec<&'e str>, name: &mut dyn FnMut(&'e Path, NameUse<'e>)| {
            walk_expression_names(e, locals, false, data_only, &mut |path, usage| {
                name(path, usage)
            });
        };
    match prop {
        Prop::Forall { var, domain, body } | Prop::Exists { var, domain, body } => {
            match domain {
                Domain::Interval { lo, hi, .. } => {
                    expr(lo, locals, name);
                    expr(hi, locals, name);
                }
                Domain::Family(table) => {
                    if data_only.is_some() {
                        let mut columns = std::collections::BTreeSet::new();
                        proposition_names(body, &mut Vec::new(), None, &mut |path, column| {
                            if let Some(column) = column.column()
                                && matches!(path.segments.as_slice(), [id] if id.text == var.text)
                            {
                                columns.insert(column);
                            }
                        });
                        for column in columns {
                            name(table, NameUse::TableColumn(column));
                        }
                    } else {
                        name(table, NameUse::FoldSource);
                    }
                }
            }
            locals.push(&var.text);
            proposition_names(body, locals, data_only, name);
            locals.pop();
        }
        Prop::Limit { var, to, lhs, rhs } => {
            expr(to, locals, name);
            locals.push(&var.text);
            expr(lhs, locals, name);
            expr(rhs, locals, name);
            locals.pop();
        }
        Prop::Invariant {
            target,
            vars,
            images,
        } => {
            name(target, NameUse::Value);
            let depth = locals.len();
            locals.extend(vars.iter().map(|var| var.text.as_str()));
            for image in images {
                expr(image, locals, name);
            }
            locals.truncate(depth);
        }
        Prop::Ode(ode) => ode.exprs(|e, bound| {
            let depth = locals.len();
            locals.extend(bound);
            expr(e, locals, name);
            locals.truncate(depth);
        }),
        Prop::Holds(e) => expr(e, locals, name),
    }
}

pub fn walk_expression_names<'e: 'l, 'l>(
    e: &'e Expr,
    locals: &mut Vec<&'l str>,
    include_bound_calls: bool,
    data_only: Option<&dyn Fn(&Path) -> bool>,
    f: &mut impl FnMut(&'e Path, NameUse<'e>),
) {
    let bound = |path: &Path, locals: &[&str]| {
        !path.declaration
            && (path
                .segments
                .first()
                .is_some_and(|s| locals.contains(&s.text.as_str()))
                || (path.segments.len() > 1
                    && !locals.is_empty()
                    && locals.contains(&path.dotted().as_str())))
    };
    match &e.kind {
        ExprKind::Name(path) => {
            if !bound(path, locals) {
                f(path, NameUse::Value);
            }
        }
        ExprKind::Call { callee, args } => {
            if include_bound_calls || !bound(callee, locals) {
                f(callee, NameUse::Call);
            }
            if let Some(name) = callee.builtin_ref()
                && let Some(call) = InterpolationCall::parse(name, args)
            {
                if !bound(call.table, locals) {
                    f(call.table, NameUse::InterpolationCoordinate(call.x_column));
                    f(call.table, NameUse::InterpolationColumn(call.y_column));
                }
                walk_expression_names(call.x, locals, include_bound_calls, data_only, f);
                if let Some(error) = call.bound {
                    walk_expression_names(error, locals, include_bound_calls, data_only, f);
                }
                return;
            }
            if callee.builtin_ref() == Some("len")
                && let [arg] = args.as_slice()
                && let ExprKind::Name(source) = &arg.value.kind
                && !bound(source, locals)
                && !bound(callee, locals)
                && data_only.is_some_and(|builtin| builtin(source))
            {
                return;
            }
            for arg in args {
                walk_expression_names(&arg.value, locals, include_bound_calls, data_only, f);
            }
        }
        ExprKind::Unary { operand, .. } => {
            walk_expression_names(operand, locals, include_bound_calls, data_only, f)
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            walk_expression_names(lhs, locals, include_bound_calls, data_only, f);
            walk_expression_names(rhs, locals, include_bound_calls, data_only, f);
        }
        ExprKind::Chain { first, links } => {
            walk_expression_names(first, locals, include_bound_calls, data_only, f);
            for (_, rhs) in links {
                walk_expression_names(rhs, locals, include_bound_calls, data_only, f);
            }
        }
        ExprKind::Deriv { var, body } => {
            // The coordinate itself is a dependency even for a constant body.
            walk_expression_names(body, locals, include_bound_calls, data_only, f);
            if !bound(var, locals) {
                f(var, NameUse::Value);
            }
        }
        ExprKind::If { guard, yes, no } => {
            for e in [guard, yes, no] {
                walk_expression_names(e, locals, include_bound_calls, data_only, f);
            }
        }
        ExprKind::Lookup {
            var,
            table,
            predicate,
            body,
        } if data_only.is_some() && matches!(&table.kind, ExprKind::Name(_)) => {
            let ExprKind::Name(path) = &table.kind else {
                unreachable!()
            };
            if !bound(path, locals) {
                for column in row_columns(&var.text, [predicate.as_ref(), body.as_ref()]) {
                    f(path, NameUse::TableColumn(column));
                }
            }
            locals.push(&var.text);
            for e in [predicate, body] {
                walk_expression_names(e, locals, include_bound_calls, data_only, f);
            }
            locals.pop();
        }
        ExprKind::Fold {
            op,
            var,
            over,
            body,
        } if data_only.is_some()
            && matches!(op.segments.as_slice(), [name] if matches!(name.text.as_str(), "sum" | "prod"))
            && let ExprKind::Name(path) = &over.kind =>
        {
            if !bound(path, locals) {
                let columns = row_columns(&var.text, [body.as_ref()]);
                if columns.is_empty() {
                    f(path, NameUse::FoldShape);
                }
                for column in columns {
                    f(path, NameUse::TableColumn(column));
                }
            }
            locals.push(&var.text);
            walk_expression_names(body, locals, include_bound_calls, data_only, f);
            locals.pop();
        }
        ExprKind::Let { var, value, body } => {
            walk_expression_names(value, locals, include_bound_calls, data_only, f);
            locals.push(&var.text);
            walk_expression_names(body, locals, include_bound_calls, data_only, f);
            locals.pop();
        }
        ExprKind::Lookup {
            var,
            table,
            predicate,
            body,
        } => {
            walk_expression_names(table, locals, include_bound_calls, data_only, f);
            locals.push(&var.text);
            for e in [predicate, body] {
                walk_expression_names(e, locals, include_bound_calls, data_only, f);
            }
            locals.pop();
        }
        ExprKind::RowIndex { table, index } => {
            for e in [table, index] {
                walk_expression_names(e, locals, include_bound_calls, data_only, f);
            }
        }
        ExprKind::Fold {
            var, over, body, ..
        } => {
            // Fold sources are resolved as tables independently of local bindings.
            if let ExprKind::Name(path) = &over.kind {
                f(path, NameUse::FoldSource);
            } else {
                walk_expression_names(over, locals, include_bound_calls, data_only, f);
            }
            locals.push(&var.text);
            walk_expression_names(body, locals, include_bound_calls, data_only, f);
            locals.pop();
        }
        ExprKind::Array(items) => {
            for item in items {
                walk_expression_names(item, locals, include_bound_calls, data_only, f);
            }
        }
        ExprKind::Subscript { base, index } => {
            walk_expression_names(base, locals, include_bound_calls, data_only, f);
            walk_expression_names(index, locals, include_bound_calls, data_only, f);
        }
        ExprKind::Index { base, column } => match &base.kind {
            ExprKind::Name(path) if !bound(path, locals) => {
                f(path, NameUse::TableColumn(&column.value))
            }
            ExprKind::RowIndex { table, index } if data_only.is_some() => {
                if let ExprKind::Name(path) = &table.kind
                    && !bound(path, locals)
                {
                    f(path, NameUse::TableColumn(&column.value));
                }
                walk_expression_names(index, locals, include_bound_calls, data_only, f);
            }
            _ => walk_expression_names(base, locals, include_bound_calls, data_only, f),
        },
        ExprKind::Number(_)
        | ExprKind::Quantity { .. }
        | ExprKind::Str(_)
        | ExprKind::Hole(_)
        | ExprKind::Error => {}
    }
}

#[doc(hidden)]
pub struct RuleInputBound<'a> {
    pub role: &'a str,
    pub input: &'a Expr,
    pub modulus: Option<&'a Expr>,
    pub op: CmpOp,
    pub limit: &'a Expr,
}

/// Mark the observations in a noise declaration. Error scales and confidence levels
/// are decision inputs. The endpoints of a published interval are observations.
pub fn noise_inputs(model: &Expr) -> impl Iterator<Item = (&Expr, bool)> {
    let args = match &model.kind {
        ExprKind::Call { callee, args }
            if callee.builtin_ref() == Some("published_interval")
                || callee.dotted() == "published_interval" =>
        {
            Some(args.as_slice())
        }
        _ => None,
    };
    let terms = args.into_iter().flatten().map(|arg| {
        let endpoint = arg
            .name
            .as_ref()
            .is_some_and(|name| matches!(name.text.as_str(), "lower" | "upper"));
        (&arg.value, endpoint)
    });
    terms.chain(args.is_none().then_some((model, false)))
}

pub fn interval_endpoints(model: &Expr) -> impl Iterator<Item = &Expr> {
    noise_inputs(model).filter_map(|(input, endpoint)| endpoint.then_some(input))
}

impl Stage {
    pub fn model_coordinate(&self) -> Option<(&Expr, &Path, &Path)> {
        let Stage::Select {
            mode: SelectMode::ModelCoordinate,
            predicate,
        } = self
        else {
            return None;
        };
        let ExprKind::Chain { first, links } = &predicate.kind else {
            return None;
        };
        let [(CmpOp::Eq, rhs)] = links.as_slice() else {
            return None;
        };
        let ExprKind::Index { base, .. } = &first.kind else {
            return None;
        };
        let (ExprKind::Name(table), ExprKind::Name(role)) = (&base.kind, &rhs.kind) else {
            return None;
        };
        Some((first, table, role))
    }
}

impl Expr {
    pub fn positional_range(&self) -> Option<(&Expr, &Expr)> {
        let ExprKind::Call { callee, args } = &self.kind else {
            return None;
        };
        match args.as_slice() {
            [lo, hi]
                if callee.builtin_ref() == Some("range")
                    && lo.name.is_none()
                    && hi.name.is_none() =>
            {
                Some((&lo.value, &hi.value))
            }
            _ => None,
        }
    }

    /// A scalar input bound, normalised so the resolved input role is on the left.
    #[doc(hidden)]
    pub fn rule_input_bound(&self) -> Option<RuleInputBound<'_>> {
        let ExprKind::Chain { first, links } = &self.kind else {
            return None;
        };
        let [(op, rhs)] = links.as_slice() else {
            return None;
        };
        let literal = |expr: &Expr| match &expr.kind {
            ExprKind::Number(_) | ExprKind::Quantity { .. } => true,
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => {
                matches!(
                    operand.kind,
                    ExprKind::Number(_) | ExprKind::Quantity { .. }
                )
            }
            _ => false,
        };
        fn operand(expr: &Expr) -> Option<(&str, Option<&Expr>)> {
            match &expr.kind {
                ExprKind::Name(path) => Some((path.role_ref()?, None)),
                ExprKind::Call { callee, args } if callee.builtin_ref() == Some("mod") => {
                    let [input, modulus] = args.as_slice() else {
                        return None;
                    };
                    let ExprKind::Name(role) = &input.value.kind else {
                        return None;
                    };
                    (input.name.is_none()
                        && modulus.name.is_none()
                        && matches!(modulus.value.kind, ExprKind::Number(_)))
                    .then_some((role.role_ref()?, Some(&modulus.value)))
                }
                _ => None,
            }
        }
        if let Some((role, modulus)) = operand(first)
            && literal(rhs)
        {
            return Some(RuleInputBound {
                role,
                modulus,
                input: first,
                op: *op,
                limit: rhs,
            });
        }
        if let Some((role, modulus)) = operand(rhs)
            && literal(first)
        {
            let reversed = match op {
                CmpOp::Eq => CmpOp::Eq,
                CmpOp::Ne => CmpOp::Ne,
                CmpOp::Lt => CmpOp::Gt,
                CmpOp::Le => CmpOp::Ge,
                CmpOp::Gt => CmpOp::Lt,
                CmpOp::Ge => CmpOp::Le,
            };
            return Some(RuleInputBound {
                role,
                modulus,
                input: rhs,
                op: reversed,
                limit: first,
            });
        }
        None
    }

    pub fn contains_derivative(&self) -> bool {
        self.any_subexpression(&|expr| matches!(expr.kind, ExprKind::Deriv { .. }))
    }

    pub fn indexes(&self, name: &str) -> bool {
        self.any_subexpression(&|expr| {
            matches!(&expr.kind, ExprKind::Index { base, .. }
                if matches!(&base.kind, ExprKind::Name(path)
                    if matches!(path.segments.as_slice(), [id] if id.text == name)))
        })
    }

    pub fn has_discrete_access(&self) -> bool {
        self.any_subexpression(&|e| match &e.kind {
            ExprKind::Lookup { .. } | ExprKind::RowIndex { .. } => true,
            ExprKind::Fold { op, over, .. } => {
                matches!(op.dotted().as_str(), "sum" | "prod") && over.positional_range().is_some()
            }
            _ => false,
        })
    }

    pub fn any_subexpression(&self, test: &impl Fn(&Expr) -> bool) -> bool {
        test(self) || self.any_child(&|expr| expr.any_subexpression(test))
    }

    pub fn any_child(&self, any: &impl Fn(&Expr) -> bool) -> bool {
        match &self.kind {
            ExprKind::Let {
                value: lhs,
                body: rhs,
                ..
            }
            | ExprKind::Fold {
                over: lhs,
                body: rhs,
                ..
            }
            | ExprKind::Binary { lhs, rhs, .. }
            | ExprKind::Subscript {
                base: lhs,
                index: rhs,
            } => any(lhs) || any(rhs),
            ExprKind::If { guard, yes, no } => any(guard) || any(yes) || any(no),
            ExprKind::Lookup {
                table,
                predicate,
                body,
                ..
            } => any(table) || any(predicate) || any(body),
            ExprKind::RowIndex { table, index } => any(table) || any(index),
            ExprKind::Chain { first, links } => {
                any(first) || links.iter().any(|(_, expr)| any(expr))
            }
            ExprKind::Array(items) => items.iter().any(any),
            ExprKind::Call { args, .. } => args.iter().any(|arg| any(&arg.value)),
            ExprKind::Index { base, .. }
            | ExprKind::Unary { operand: base, .. }
            | ExprKind::Deriv { body: base, .. } => any(base),
            _ => false,
        }
    }

    pub fn reads(&self, name: &str) -> bool {
        let mut found = false;
        expression_names(self, &mut Vec::new(), false, &mut |p, usage| {
            found |= !matches!(
                usage,
                NameUse::Call | NameUse::FoldSource | NameUse::FoldShape
            ) && !p.declaration
                && matches!(p.segments.as_slice(),[id] if id.text == name)
        });
        found
    }
}

pub struct InterpolationCall<'a> {
    pub table: &'a Path,
    pub x_column: &'a str,
    pub y_column: &'a str,
    pub x: &'a Expr,
    pub bound: Option<&'a Expr>,
    pub monotone: bool,
}

impl<'a> InterpolationCall<'a> {
    pub fn parse(name: &str, args: &'a [Arg]) -> Option<Self> {
        let monotone = match name {
            "interp_linear" => false,
            "interp_monotone" => true,
            _ => return None,
        };
        let [table, x_column, y_column, x, rest @ ..] = args else {
            return None;
        };
        let bound = match rest {
            [] => None,
            [bound] if !monotone => Some(&bound.value),
            _ => return None,
        };
        if args.iter().any(|arg| arg.name.is_some()) {
            return None;
        }
        let (ExprKind::Name(table), ExprKind::Str(x_column), ExprKind::Str(y_column)) = (
            &table.value.kind,
            &x_column.value.kind,
            &y_column.value.kind,
        ) else {
            return None;
        };
        Some(Self {
            table,
            x_column,
            y_column,
            x: &x.value,
            bound,
            monotone,
        })
    }
}
