use plumb_domain::{AssumptionKind, Factor, Finding};
use plumb_syntax::ir::{ArtifactKind, Dim};
use serde::Serialize;
use std::collections::{BTreeMap, BTreeSet};

pub type Id = String;

#[derive(Clone, Debug, Serialize)]
pub struct Inspection {
    pub entry: String,
    pub theories: Vec<Theory>,
    pub graph: Graph,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub missing_backend_evidence: Vec<BackendRequirement>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub impact: Option<Impact>,
}

#[derive(Clone, Debug, Serialize)]
pub struct BackendRequirement {
    pub case: Option<String>,
    pub message: String,
    pub location: Option<Location>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Graph {
    pub nodes: Vec<Node>,
    pub edges: Vec<Edge>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Impact {
    pub symbol: Id,
    pub possible: Vec<Dependent>,
    pub obligations: Vec<Id>,
    pub currently_evaluated: Vec<Id>,
    pub change_evaluated: bool,
}

#[derive(Clone, Debug, Serialize)]
pub struct Dependent {
    pub id: Id,
    pub distance: usize,
    pub via: Id,
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub struct Location {
    pub file: String,
    pub start_byte: u32,
    pub end_byte: u32,
    pub line: u32,
    pub column: u32,
    pub end_line: u32,
    pub end_column: u32,
}

#[derive(Clone, Debug, Serialize)]
pub struct Theory {
    pub id: Id,
    pub name: String,
    pub extends: Option<Id>,
    pub variant: bool,
    pub parameters: Vec<Member>,
    pub definitions: Vec<Member>,
    pub predictions: Vec<Member>,
    pub constraints: Vec<Id>,
    pub assumes: Vec<Id>,
    pub relaxed: Vec<Id>,
    pub without: Vec<Id>,
    pub premises: BTreeSet<Id>,
    pub unresolved: BTreeMap<String, String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct Member {
    pub name: String,
    pub node: Id,
    pub status: Inheritance,
    pub declared_by: Id,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub mixin: Option<Id>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub overrides: Option<Id>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Inheritance {
    Declared,
    Inherited,
    Overridden,
}

#[derive(Clone, Debug, Serialize)]
pub struct Node {
    pub id: Id,
    pub name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub case: Option<String>,
    pub aliases: BTreeSet<String>,
    pub location: Option<Location>,
    #[serde(flatten)]
    pub detail: Detail,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub quantity: Option<Quantity>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub finding: Option<Box<Finding>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub factor: Option<Box<Factor>>,
}

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Detail {
    Module,
    Theory,
    Mixin,
    AssumptionBundle,
    Assumption {
        category: AssumptionKind,
        statement: String,
        generated: bool,
        states: Option<String>,
    },
    Unit {
        authority: String,
    },
    Convention {
        authority: Option<String>,
    },
    Definition {
        theory: Option<Id>,
        #[serde(skip_serializing_if = "Option::is_none")]
        specialization_of: Option<Id>,
        parameters: Vec<Argument>,
        valid_when: Option<String>,
        fixed: Option<Fixed>,
    },
    Parameter {
        domain: Option<Bounds>,
        backend: Option<String>,
    },
    Constraint {
        predicate: String,
        declared_by: Id,
    },
    Role {
        description: String,
        coordinates: Vec<CoordinateRole>,
    },
    Bridge {
        theory: Id,
        grants: Vec<Id>,
    },
    Prediction {
        bridge: Id,
        theory: Id,
        binders: Vec<String>,
        grants: Vec<Id>,
        shifts: Vec<Shift>,
    },
    Rule {
        inputs: Vec<Id>,
        requires: Vec<Id>,
        grants: Vec<Id>,
        valid_when: Vec<String>,
    },
    RuleArm {
        rule: Id,
        binders: Vec<String>,
    },
    Observable {
        layer: Layer,
        stages: Vec<Stage>,
    },
    Nuisance {
        prior: String,
    },
    Bounded {
        bound: String,
    },
    Correlation {
        pair: [Id; 2],
        covariance: String,
    },
    Condition {
        parameters: Vec<Argument>,
        proposition: String,
    },
    Catalogue {
        statement: String,
    },
    Release {
        statement: String,
    },
    Data {
        path: String,
        sha256: Option<String>,
    },
    ProofProject,
    Artifact {
        format: ArtifactKind,
        dataset_sha256: Option<String>,
        rows: Option<u64>,
        axes: Vec<Id>,
        includes: Vec<Id>,
        columns: Vec<String>,
        coordinates: Vec<Axis>,
    },
    Table {
        rows: usize,
        columns: Vec<String>,
    },
    Column,
    Benchmark,
    Fit {
        checker: String,
        binder: String,
        offset: Option<String>,
        clauses: Vec<FitClause>,
        judges: Vec<Judge>,
    },
    FitOutput {
        fit: Id,
        members: Vec<Id>,
    },
    Claim {
        checker: String,
        goal: String,
        discharges: Vec<Id>,
        judges: Vec<Judge>,
        #[serde(skip_serializing_if = "Option::is_none")]
        external: Option<ExternalProof>,
    },
    Comparison {
        checker: String,
        model: String,
        judges: Vec<Judge>,
        parameters_read: BTreeSet<String>,
        plan_error: Option<String>,
    },
    Open {
        phenomenon: String,
    },
    Scope {
        policies: Vec<String>,
    },
    ScopeBlock {
        accept: Vec<String>,
    },
    Audit {
        theory: Id,
        scope: Id,
        fixed: BTreeMap<String, String>,
        free: BTreeSet<String>,
        published_fit: Option<String>,
    },
    Joint,
}

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum ExternalProof {
    Sidecar {
        file: Id,
        refute: bool,
    },
    Lake {
        project: Id,
        module: String,
        theorem: String,
        refute: bool,
    },
}

impl Detail {
    pub fn is_obligation(&self) -> bool {
        matches!(
            self,
            Self::Claim { .. }
                | Self::Comparison { .. }
                | Self::Open { .. }
                | Self::Fit { .. }
                | Self::ScopeBlock { .. }
                | Self::Joint
        )
    }
}

#[derive(Clone, Debug, Serialize)]
pub struct Fixed {
    pub source: Id,
    pub premise: Id,
}

#[derive(Clone, Debug, Serialize)]
pub struct Bounds {
    pub lo: String,
    pub hi: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct Argument {
    pub name: String,
    pub ty: String,
}

#[derive(Clone, Debug, Serialize, Default)]
pub struct Quantity {
    #[serde(skip_serializing_if = "Option::is_none")]
    pub ty: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub unit: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub dimension: Option<Dim>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub role: Option<Id>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub axes: Option<Id>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub expression: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub source: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub coherent_value: Option<Value>,
}

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Value {
    Exact { coefficient: String, pi_power: i32 },
    Enclosure { lo: String, hi: String },
}

#[derive(Clone, Debug, Serialize)]
pub struct Axis {
    pub id: String,
    pub role: Option<Id>,
    pub role_name: Option<String>,
    pub unit: String,
    pub coordinate: String,
    pub object: Option<String>,
    pub components: Vec<Coordinate>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub coordinate_error: Option<String>,
}

#[derive(Clone, Debug, Serialize)]
pub struct CoordinateRole {
    pub name: String,
    pub role: Id,
    pub expected_unit: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct Coordinate {
    pub name: String,
    pub source_key: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub role: Option<Id>,
    pub dimension: Dim,
    pub coherent_value: Value,
}

#[derive(Clone, Debug, Serialize)]
pub struct Shift {
    pub systematic: Id,
    pub along: String,
}

#[derive(Clone, Debug, Serialize)]
pub struct NoiseArgument {
    pub name: Option<String>,
    pub quantity: Quantity,
}

#[derive(Clone, Debug, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Layer {
    Measurement,
    Inference,
    Prediction,
}

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Stage {
    Value {
        expression: String,
    },
    Transform {
        variable: String,
        body: String,
    },
    Shared(Shift),
    Bounded {
        name: String,
        bound: String,
        along: String,
    },
    Noise {
        model: String,
        family: Option<String>,
        arguments: Vec<NoiseArgument>,
        assuming: Vec<Id>,
    },
    NoNoise {
        assuming: Vec<Id>,
    },
    Select {
        mode: String,
        predicate: String,
    },
    Conditioned {
        on: String,
        requires: Vec<Id>,
        valid_when: Option<String>,
    },
    DerivedFrom {
        sources: Vec<Id>,
    },
    Assuming {
        premises: Vec<Id>,
    },
    Supersedes {
        target: Id,
        unless: Vec<Id>,
    },
}

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum FitClause {
    Pin {
        parameters: Vec<String>,
        source: Id,
    },
    Free {
        name: String,
        domain: Option<Bounds>,
    },
    Valid {
        name: String,
        domain: Bounds,
    },
    Defect {
        bound: String,
    },
    Projected {
        basis: Id,
        rounding: Option<String>,
        discard_contrasts: bool,
    },
    Emit {
        outputs: Vec<Id>,
    },
    View {
        output: Id,
    },
}

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Judge {
    At {
        name: String,
        value: Binding,
    },
    Witness {
        name: String,
        value: Binding,
    },
    Accept {
        expression: String,
    },
    Assuming {
        premises: Vec<Id>,
    },
    Expect {
        class: String,
        detail: Option<String>,
        by: Vec<String>,
    },
}

#[derive(Clone, Debug, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum Binding {
    Point { expression: String },
    Interval(Bounds),
}

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
pub struct Edge {
    pub from: Id,
    pub to: Id,
    pub kind: Relation,
    pub location: Option<Location>,
    pub dependency: bool,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Relation {
    Imports,
    Contains,
    Extends,
    Inherits,
    Specializes,
    Overrides,
    Withdraws,
    Relaxes,
    Includes,
    Reads,
    Calls,
    UsesUnit,
    Role,
    CoordinateRole,
    Assumes,
    Requires,
    Ledger,
    Discharge,
    DischargeTarget,
    Validity,
    FixedInput,
    EmpiricalInput,
    Conditioning,
    DerivedFrom,
    Shared,
    Noise,
    Selection,
    Supersedes,
    Data,
    Axes,
    Column,
    Maps,
    Produces,
    Predicts,
    Reduces,
    Observes,
    Model,
    Candidate,
    Parameter,
    Binding,
    Threshold,
    Witness,
    Design,
    Projection,
    Pin,
    EmittedBy,
    Correlation,
    After,
    Upstream,
    Evidence,
    Policy,
    Checks,
    Replacement,
    Routed,
}

impl Relation {
    pub(super) fn declaration_link(self) -> bool {
        matches!(self, Self::Inherits | Self::DischargeTarget)
    }

    pub(super) fn dependency(self) -> bool {
        !self.declaration_link()
            && !matches!(
                self,
                Self::Contains
                    | Self::Extends
                    | Self::Overrides
                    | Self::Withdraws
                    | Self::Relaxes
                    | Self::Supersedes
                    | Self::Produces
                    | Self::Imports
            )
    }
}
