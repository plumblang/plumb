use super::*;
use plumb_evaluate::compare::Real;
use plumb_evaluate::compare::eval::{Ctx, Env, Ev};
use plumb_evaluate::compare::forward::manifest_coordinates;
use plumb_evaluate::num::{UnitScale, q_canonical};
use plumb_syntax::ir::{
    ArtifactKind, AxesArtifact, Dim, DimRatVec, LoadedArtifact, ObservableShape, role_type_dim,
    type_arg_dim,
};
use plumb_syntax::parser::{prop_text, select_spelling};

impl From<Real> for Value {
    fn from(value: Real) -> Self {
        match value {
            Real::Exact(q) => Self::Exact {
                coefficient: q_canonical(&q),
                pi_power: 0,
            },
            Real::PiPower(q, pi_power) => Self::Exact {
                coefficient: q_canonical(&q),
                pi_power,
            },
            Real::Approx(x) => Self::Enclosure {
                lo: q_canonical(&x.lo),
                hi: q_canonical(&x.hi),
            },
        }
    }
}

pub fn coordinate_roles(
    p: &ResolvedProgram,
    role: &plumb_syntax::ir::ResolvedRole,
) -> Vec<CoordinateRole> {
    role.coordinates
        .iter()
        .map(|coordinate| {
            let name = coordinate.role.dotted();
            let (module, original) = symbol_id(p, &name);
            CoordinateRole {
                name: coordinate.name.text.clone(),
                role: format!("{module}::{original}"),
                expected_unit: type_text(&p.roles[&name].ty),
            }
        })
        .collect()
}

impl Quantity {
    pub(super) fn typed(units: &plumb_syntax::ir::Units, ty: &Type) -> Self {
        let dimension = role_type_dim(units, ty);
        Self {
            ty: Some(type_text(ty)),
            unit: dimension.as_ref().map(|_| type_text(ty)),
            dimension,
            ..Self::default()
        }
    }
}

impl Build<'_> {
    pub(super) fn expression(
        &self,
        quantity: &mut Quantity,
        expr: &Expr,
        theory: Option<&ResolvedTheory>,
        scalar: bool,
    ) {
        quantity.expression = Some(text(expr));
        quantity.source = self.source(expr.span);
        if quantity.unit.is_none()
            && let ExprKind::Quantity { unit, .. } = &expr.kind
        {
            let ty = Type::Unit(unit.clone());
            quantity.unit = Some(type_text(&ty));
            if quantity.dimension.is_none() {
                quantity.dimension = role_type_dim(&self.p.units, &ty);
            }
        }
        if scalar {
            // No witness, row, measured operand or parameter is implicitly supplied.
            let ctx = Ctx::new(self.program);
            let one = UnitScale::one();
            let mut ev = Ev::root(&ctx, None, &one);
            ev.theory = theory;
            ev.parameter_theory = theory;
            quantity.coherent_value = ev.real(expr, &Env::new()).ok().map(Value::from);
        }
    }

    pub(super) fn quantities(&mut self) {
        for (symbol, u) in &self.p.units {
            let id = unit_id(symbol);
            let q = Quantity {
                unit: Some(symbol.clone()),
                dimension: DimRatVec::from_unit_symbol(&self.p.units, symbol).map(Dim::from_vec),
                coherent_value: Some(Value::Exact {
                    coefficient: q_canonical(&u.exact),
                    pi_power: u.pi_pow,
                }),
                expression: u.scale.as_ref().map(text),
                source: u.scale.as_ref().and_then(|e| self.source(e.span)),
                ..Quantity::default()
            };
            self.node(
                &id,
                symbol,
                Some(u.span),
                Detail::Unit {
                    authority: u.authority.clone(),
                },
                Some(q),
            );
            if let Some(scale) = &u.scale {
                self.global(&id, scale, Relation::Reads);
            }
        }
        for (key, c) in &self.p.conventions {
            let mut q = Quantity::typed(&self.p.units, &c.ty);
            self.expression(&mut q, &c.value, None, true);
            let id = self.declare(
                key,
                c.name_span,
                Detail::Convention {
                    authority: c.authority.clone(),
                },
                Some(q),
            );
            self.units(&id, &c.ty);
            self.global(&id, &c.value, Relation::Reads);
        }
        for (key, a) in &self.p.assumptions {
            let id = self.declare(
                key,
                a.name_span,
                Detail::Assumption {
                    category: a.kind,
                    statement: a.statement.clone(),
                    generated: false,
                    states: a.discharge.as_ref().map(|d| prop_text(&d.states)),
                },
                None,
            );
            if let Some(d) = &a.discharge {
                self.prop(&id, &d.states, Vec::new());
                if let Some(claim) = &d.claim {
                    self.path(&id, claim, Relation::Discharge);
                }
            }
        }
        for (key, role) in &self.p.roles {
            let id = self.declare(
                key,
                role.name_span,
                Detail::Role {
                    description: role.doc.clone(),
                    coordinates: coordinate_roles(self.p, role),
                },
                Some(Quantity::typed(&self.p.units, &role.ty)),
            );
            self.units(&id, &role.ty);
            for axis in &role.coordinates {
                self.edge(
                    &id,
                    &self.id(&axis.role.dotted()),
                    Relation::CoordinateRole,
                    Some(axis.role.span),
                );
            }
        }
        self.data();
        for (key, d) in &self.p.defs {
            self.definition(key, &d.def, None);
        }
        for (key, c) in &self.p.conditions {
            let id = self.declare(
                key,
                c.name_span,
                Detail::Condition {
                    parameters: arguments(&c.params),
                    proposition: prop_text(&c.body),
                },
                None,
            );
            self.prop(
                &id,
                &c.body,
                c.params.iter().map(|p| p.name.text.as_str()).collect(),
            );
            for param in &c.params {
                self.units(&id, &param.ty);
            }
        }
        for (key, n) in &self.p.nuisances {
            let id = self.declare(
                key,
                n.name_span,
                Detail::Nuisance {
                    prior: text(&n.prior),
                },
                Some(Quantity::typed(&self.p.units, &n.ty)),
            );
            self.units(&id, &n.ty);
            self.global(&id, &n.prior, Relation::Noise);
            self.paths(&id, &n.assuming, Relation::Assumes);
        }
        for (key, b) in &self.p.bounded {
            let id = self.declare(
                key,
                b.name_span,
                Detail::Bounded {
                    bound: text(&b.bound),
                },
                None,
            );
            self.expr(
                &id,
                &b.bound,
                Lexical::default(),
                &["delta", &b.name],
                Relation::Validity,
            );
            self.paths(&id, &b.assuming, Relation::Assumes);
        }
        for (key, c) in &self.p.correlations {
            let id = self.declare(
                key,
                c.cov.span,
                Detail::Correlation {
                    pair: c.pair.each_ref().map(|path| self.id(&path.dotted())),
                    covariance: text(&c.cov),
                },
                None,
            );
            self.paths(&id, &c.pair, Relation::Observes);
            self.paths(&id, &c.assuming, Relation::Assumes);
            self.global(&id, &c.cov, Relation::Noise);
        }
        for (key, obs) in &self.p.observables {
            if self.p.fit_target(key).is_some() {
                continue;
            }
            let id = self.id(key);
            let mut q = self.observable_quantity(key);
            let stages = obs
                .stages
                .iter()
                .map(|s| self.stage(&id, &s.node, &mut q))
                .collect();
            let layer = match obs.layer {
                ast::Layer::Measurement => Layer::Measurement,
                ast::Layer::Inference => Layer::Inference,
                ast::Layer::Prediction => Layer::Prediction,
            };
            self.declare(
                key,
                obs.name_span,
                Detail::Observable { layer, stages },
                Some(q),
            );
        }
    }

    pub(super) fn observable_quantity(&mut self, key: &str) -> Quantity {
        let Some(obs) = self.p.observables.get(key) else {
            return Quantity::default();
        };
        let id = self.id(key);
        let mut q = Quantity::typed(&self.p.units, &obs.ty);
        self.units(&id, &obs.ty);
        if let Some(shape) = self.program.observable_shapes.get(key) {
            q.dimension = Some(shape.dim().clone());
            if let Type::Named { args, .. } = &obs.ty
                && let [_, unit] = args.as_slice()
            {
                q.unit = self.arg_unit(unit);
            }
            match shape {
                ObservableShape::Scalar { role, .. } => {
                    let role = self.id(role);
                    self.edge(&id, &role, Relation::Role, Some(obs.name_span));
                    q.role = Some(role);
                }
                ObservableShape::Vector { axes, .. } => {
                    let axes = self.id(axes);
                    self.edge(&id, &axes, Relation::Axes, Some(obs.name_span));
                    q.axes = Some(axes);
                }
            }
        }
        q
    }

    fn arg_unit(&self, arg: &TypeArg) -> Option<String> {
        match arg {
            TypeArg::Unit(unit) => Some(type_text(&Type::Unit(unit.clone()))),
            TypeArg::Name(path) => Some(path.dotted()),
            TypeArg::Scaled(s) => self.source(s.span),
        }
    }

    fn stage(&mut self, id: &str, stage: &ast::Stage, q: &mut Quantity) -> Stage {
        use ast::Stage as S;
        let none = Lexical::default();
        match stage {
            S::Value(e) => {
                self.global(id, e, Relation::Reads);
                self.expression(q, e, None, q.role.is_some());
                Stage::Value {
                    expression: text(e),
                }
            }
            S::Transform { var, body } => {
                self.expr(id, body, none, &[&var.text], Relation::Reads);
                Stage::Transform {
                    variable: var.text.clone(),
                    body: text(body),
                }
            }
            S::Shared { nuisance, along } => {
                self.global(id, along, Relation::Shared);
                Stage::Shared(Shift {
                    systematic: self.path(id, nuisance, Relation::Shared),
                    along: text(along),
                })
            }
            S::Bounded { name, bound, along } => {
                self.expr(id, bound, none, &["delta", &name.text], Relation::Validity);
                self.global(id, along, Relation::Shared);
                Stage::Bounded {
                    name: name.text.clone(),
                    bound: text(bound),
                    along: text(along),
                }
            }
            S::Noise { model, assuming } => {
                self.global(id, model, Relation::Noise);
                let (family, arguments) = match &model.kind {
                    ExprKind::Call { callee, args } => {
                        let arguments = args
                            .iter()
                            .map(|arg| {
                                let mut quantity = Quantity::default();
                                self.expression(&mut quantity, &arg.value, None, true);
                                NoiseArgument {
                                    name: arg.name.as_ref().map(|n| n.text.clone()),
                                    quantity,
                                }
                            })
                            .collect();
                        (Some(callee.display_name()), arguments)
                    }
                    _ => (None, Vec::new()),
                };
                Stage::Noise {
                    model: text(model),
                    family,
                    arguments,
                    assuming: self.paths(id, assuming, Relation::Assumes),
                }
            }
            S::NoNoise(paths) => Stage::NoNoise {
                assuming: self.paths(id, paths, Relation::Assumes),
            },
            S::Select { mode, predicate } => {
                self.expr(id, predicate, none, &["x"], Relation::Selection);
                if let Some((_, _, role)) = stage.model_coordinate() {
                    self.path(id, role, Relation::Selection);
                }
                Stage::Select {
                    mode: select_spelling(*mode).to_owned(),
                    predicate: text(predicate),
                }
            }
            S::Conditioned {
                on,
                requires,
                valid_when,
            } => {
                if let Some(e) = valid_when {
                    self.expr(
                        id,
                        e,
                        none,
                        &["observed", "predicted", "fiducial"],
                        Relation::Validity,
                    );
                }
                Stage::Conditioned {
                    on: on.text.clone(),
                    requires: self.paths(id, requires, Relation::Conditioning),
                    valid_when: valid_when.as_ref().map(text),
                }
            }
            S::DerivedFrom(paths) => {
                for path in paths {
                    let name = path.dotted();
                    if name.starts_with("benchmark.") && !self.p.symbol_origins.contains_key(&name)
                    {
                        self.node(
                            &self.id(&name),
                            &name,
                            Some(path.span),
                            Detail::Benchmark,
                            None,
                        );
                    }
                }
                Stage::DerivedFrom {
                    sources: self.paths(id, paths, Relation::DerivedFrom),
                }
            }
            S::Assuming(paths) => Stage::Assuming {
                premises: self.paths(id, paths, Relation::Assumes),
            },
            S::Supersedes { target, unless } => Stage::Supersedes {
                target: self.path(id, target, Relation::Supersedes),
                unless: self.paths(id, unless, Relation::Requires),
            },
        }
    }

    fn coordinates(&mut self, key: &str, axis: &AxesArtifact) -> Vec<Axis> {
        let id = self.id(key);
        axis.items
            .iter()
            .enumerate()
            .map(|(i, row)| {
                let role = self
                    .program
                    .axes_roles
                    .get(key)
                    .and_then(|v| v.get(i))
                    .and_then(Option::as_deref)
                    .or_else(|| self.p.axis_item_role(row).ok())
                    .map(|name| self.id(name));
                if let Some(role) = &role {
                    self.edge(&id, role, Relation::Role, None);
                }
                let parsed = manifest_coordinates(&self.p.units, row);
                let coordinate_error = parsed.as_ref().err().cloned();
                let components = parsed
                    .unwrap_or_default()
                    .into_iter()
                    .map(|c| {
                        let role = c.role.as_deref().map(|name| self.id(name));
                        if let Some(key) = &role {
                            self.edge(&id, key, Relation::CoordinateRole, None);
                        }
                        Coordinate {
                            source_key: c.source.unwrap_or_else(|| c.name.clone()),
                            role,
                            name: c.name,
                            dimension: Dim::from_vec(c.dim),
                            coherent_value: c.value_si.into(),
                        }
                    })
                    .collect();
                Axis {
                    id: row.id.clone(),
                    role,
                    role_name: row.role.clone(),
                    unit: row.unit.clone(),
                    coordinate: row.coordinate.clone(),
                    object: row.object.clone(),
                    components,
                    coordinate_error,
                }
            })
            .collect()
    }

    fn data(&mut self) {
        for (key, release) in &self.p.releases {
            let id = self.declare(
                key,
                release.span,
                Detail::Release {
                    statement: release.statement.clone(),
                },
                None,
            );
            for path in release.objects.iter().chain(&release.covariance) {
                self.path(&id, path, Relation::Data);
            }
        }
        for (key, table) in &self.p.tables {
            let id = self.declare(
                key,
                table.name_span,
                Detail::Table {
                    rows: table.rows.len(),
                    columns: table.columns.iter().map(|c| c.text.clone()).collect(),
                },
                None,
            );
            for col in &table.columns {
                let column = self.column(key, &col.text);
                self.node(
                    &column,
                    &format!("{key}.{}", col.text),
                    Some(col.span),
                    Detail::Column,
                    None,
                );
                self.edge(&column, &id, Relation::Column, Some(col.span));
                for cell in table.cells(Some(&col.text)) {
                    self.global(&column, cell, Relation::Reads);
                }
            }
        }
        for (key, data) in &self.program.artifacts {
            if self.p.artifacts.contains_key(key) {
                continue;
            }
            let LoadedArtifact::Axes(axis, digest) = data else {
                continue;
            };
            let coordinates = self.coordinates(key, axis);
            self.node(
                &self.id(key),
                &format!("{} axes", axis.id),
                self.p.observables.get(&axis.id).map(|obs| obs.name_span),
                Detail::Artifact {
                    format: ArtifactKind::Axes,
                    dataset_sha256: Some(digest.clone()),
                    rows: Some(coordinates.len() as u64),
                    axes: Vec::new(),
                    includes: Vec::new(),
                    columns: Vec::new(),
                    coordinates,
                },
                None,
            );
        }
        for (key, art) in &self.p.artifacts {
            let id = self.id(key);
            let mut rows = art.rows.map(|(n, _)| n);
            let mut coordinates = Vec::new();
            let mut columns = Vec::new();
            let dataset_sha256 = match self.program.artifacts.get(key) {
                Some(LoadedArtifact::Axes(axis, digest)) => {
                    rows = Some(axis.items.len() as u64);
                    coordinates = self.coordinates(key, axis);
                    Some(digest.clone())
                }
                Some(LoadedArtifact::Table(table, source)) => {
                    columns.clone_from(&table.columns);
                    rows = Some(table.rows.len() as u64);
                    for col in &columns {
                        let column = self.column(key, col);
                        let arg = self
                            .program
                            .typed_tables
                            .get(key)
                            .and_then(|t| t.columns.get(col))
                            .map(|(arg, _)| arg);
                        let q = arg.map(|arg| Quantity {
                            unit: self.arg_unit(arg),
                            dimension: Some(type_arg_dim(&self.p.units, arg)),
                            ..Quantity::default()
                        });
                        self.node(
                            &column,
                            &format!("{key}.{col}"),
                            arg.map(TypeArg::span),
                            Detail::Column,
                            q,
                        );
                        self.edge(&column, &id, Relation::Column, arg.map(TypeArg::span));
                    }
                    Some(source.dataset_sha256().into_owned())
                }
                Some(LoadedArtifact::Dense(d, source, _)) => {
                    rows = d.shape.first().map(|&n| n as u64);
                    Some(source.dataset_sha256().into_owned())
                }
                Some(LoadedArtifact::Matrix(m, digest)) => {
                    rows = Some(m.entries.len() as u64);
                    Some(digest.clone())
                }
                _ => None,
            };
            if let Some((path, _)) = &art.from {
                self.file(&id, path, Relation::Data);
            }
            if let Some(release) = &art.release {
                self.path(&id, release, Relation::Data);
            }
            let axes = self.paths(&id, &art.axes, Relation::Axes);
            let includes = self.paths(&id, &art.includes, Relation::Includes);
            self.units(&id, &art.ty);
            self.declare(
                key,
                art.name_span,
                Detail::Artifact {
                    format: art.kind,
                    dataset_sha256,
                    rows,
                    axes,
                    includes,
                    columns,
                    coordinates,
                },
                Some(Quantity::typed(&self.p.units, &art.ty)),
            );
        }
    }

    pub(super) fn file_key(&self, path: &ast::StrLit) -> String {
        if self
            .sources
            .get(&path.span.file)
            .is_some_and(|s| s.is_std())
            || self
                .source_modules
                .get(&path.span.file)
                .is_some_and(|m| plumb_stdlib::is_std_module(m))
        {
            format!("{}{}", plumb_stdlib::STD_ARTIFACT_PREFIX, path.value)
        } else {
            path.value.clone()
        }
    }

    pub(super) fn file(&mut self, owner: &str, path: &ast::StrLit, kind: Relation) -> Id {
        self.pinned_file(owner, &self.file_key(path), Some(path.span), kind)
    }

    pub(super) fn pinned_file(
        &mut self,
        owner: &str,
        key: &str,
        span: Option<Span>,
        kind: Relation,
    ) -> Id {
        let id = format!("data:{key}");
        let sha256 = self.store.sha256_for_path(key).map(str::to_owned);
        self.node(
            &id,
            key,
            span,
            Detail::Data {
                path: key.to_owned(),
                sha256,
            },
            None,
        );
        self.edge(owner, &id, kind, span);
        id
    }
}

pub(super) fn arguments(params: &[ast::Param]) -> Vec<Argument> {
    params
        .iter()
        .map(|p| Argument {
            name: p.name.text.clone(),
            ty: type_text(&p.ty),
        })
        .collect()
}
