use super::theories::plan_error;
use super::*;
use crate::audit::{self, AuditMode};
use plumb_domain::AssumptionLedger;
use plumb_evaluate::compare::ComparisonMemo;
use plumb_evaluate::ledger::own_obligation_ledger;
use plumb_evaluate::linalg::CertificateSession;
use plumb_evaluate::roles::compare_plan;
use plumb_syntax::ast::{
    BindingValue, FitClause as Clause, Goal, ItemKind, MethodArg, ScopeEntry, ScopePolicy,
};
use plumb_syntax::ir::{ResolvedCompare, ResolvedFit};
use plumb_syntax::parser::goal_text;
use plumb_syntax::span::Spanned;

impl Build<'_> {
    pub(super) fn obligations(
        &mut self,
        parsed: &ParsedProgram,
        audit: Option<&Audit<'_>>,
        evaluate: bool,
    ) {
        let inline = parsed.directive.as_ref().map(|(theory, scope)| Audit {
            theory,
            scope,
            witness: None,
            fixed: None,
            mode: AuditMode::Search,
        });
        let audit = audit.or(inline.as_ref());
        for (key, c) in &self.p.claims {
            let id = self.id(key);
            let judges = self.judges(&id, &c.judges, &[]);
            let discharges = self.paths(&id, &c.discharges, Relation::DischargeTarget);
            let external = c
                .method
                .arg
                .as_ref()
                .filter(|_| c.method.name.text == "lean")
                .map(|arg| self.external_proof(&id, arg));
            self.declare(
                key,
                c.name_span,
                Detail::Claim {
                    checker: c.method.name.text.clone(),
                    goal: goal_text(&c.goal),
                    discharges,
                    judges,
                    external,
                },
                None,
            );
            match &c.goal {
                Goal::Prop(prop) => self.prop(&id, prop, Vec::new()),
                Goal::Relation {
                    subject, condition, ..
                } => {
                    self.global(&id, subject, Relation::Reads);
                    self.global(&id, condition, Relation::Conditioning);
                    if let Some(t) = self.p.claim_theory(&c.goal) {
                        self.condition_members(&id, t, condition);
                    }
                }
            }
        }
        for (key, f) in &self.p.fits {
            self.fit(key, f);
        }
        for (key, open) in &self.p.open_obligations {
            self.declare(
                key,
                open.span,
                Detail::Open {
                    phenomenon: open.phenomenon.clone(),
                },
                None,
            );
        }
        for cmp in self.p.compares.values() {
            self.comparison(cmp, false);
        }
        self.scopes();
        let audit_id = audit.and_then(|a| self.audit(parsed, a));
        for (name, deps) in &self.prepared.plan.1 {
            for dep in deps {
                self.edge(&self.id(name), &self.id(dep), Relation::Upstream, None);
            }
        }
        for (name, deps) in audit::route_predecessors(self.program) {
            for dep in deps {
                self.edge(&self.id(&name), &self.id(&dep), Relation::Replacement, None);
            }
        }
        let certificates = CertificateSession::default();
        let memo = ComparisonMemo::new(&certificates);
        let mut factors = BTreeMap::new();
        let mut routed = audit::Routed::new();
        // Empty external evidence is intentional. In particular a Lean sidecar
        // can only produce a blocked finding during inspection.
        let findings = if evaluate {
            let mut findings = crate::evaluate_obligations(
                self.program,
                &BTreeMap::new(),
                &self.prepared.plan,
                &memo,
                &mut factors,
                &mut routed,
                &self.prepared.seeds,
                None,
            );
            if let Some(audit) = audit {
                audit.finish(self.program, &mut findings, &routed, &memo, &factors);
            }
            findings
        } else {
            BTreeMap::new()
        };
        for cmp in routed.values() {
            self.comparison(cmp, true);
        }
        for key in self
            .p
            .claims
            .keys()
            .chain(self.p.fits.keys())
            .chain(self.p.compares.keys())
        {
            if !findings.contains_key(key) {
                self.ledger(key, &own_obligation_ledger(self.program, key));
            }
        }
        for (key, finding) in findings {
            let id = self.id(&key);
            if !self.index.nodes.contains_key(&id) {
                self.node(&id, &key, None, Detail::Joint, None);
                if let Some(audit) = &audit_id {
                    self.edge(audit, &id, Relation::Checks, None);
                }
                if let Some((scope, check)) = key.rsplit_once("::")
                    && let Some(s) = self.p.scopes.get(scope)
                {
                    self.edge(&id, &self.id(scope), Relation::Policy, Some(s.name_span));
                    if check == "q_dmap" {
                        self.edge(
                            &id,
                            &self.id(&s.block_id("global_joint")),
                            Relation::Upstream,
                            None,
                        );
                    }
                    let scopes = if check == "shared_witness" {
                        self.p.scope_closure(scope)
                    } else {
                        BTreeSet::from([scope])
                    };
                    for scope in scopes {
                        let s = &self.p.scopes[scope];
                        for block in s.entries.iter().filter_map(|e| s.obligation_id(&e.node)) {
                            self.edge(&id, &self.id(&block), Relation::Upstream, None);
                        }
                        if check == "shared_witness" && s.q_dmap_limit().is_some() {
                            self.edge(
                                &id,
                                &self.id(&s.block_id("q_dmap")),
                                Relation::Upstream,
                                None,
                            );
                        }
                    }
                }
            }
            self.ledger(&key, &finding.assumptions);
            if let Some(node) = self.index.nodes.get_mut(&id) {
                node.finding = Some(Box::new(finding));
            }
        }
        for (key, factor) in factors {
            let id = self.id(&key);
            if let Some(node) = self.index.nodes.get_mut(&id) {
                node.factor = Some(Box::new(std::sync::Arc::unwrap_or_clone(factor)));
            }
        }
    }

    fn external_proof(&mut self, id: &str, arg: &MethodArg) -> ExternalProof {
        let refute = arg.is_refutation();
        match arg {
            MethodArg::Str(path) | MethodArg::LeanRefute(path) => ExternalProof::Sidecar {
                file: self.file(id, path, Relation::Evidence),
                refute,
            },
            MethodArg::Lake {
                project,
                theorem,
                module,
                ..
            } => {
                let path = self.file_key(project);
                let node = format!("project:{path}");
                self.node(&node, &path, Some(project.span), Detail::ProofProject, None);
                self.edge(id, &node, Relation::Evidence, Some(project.span));
                let prefix = format!("{path}/");
                for &file in self.lake_sources {
                    if file.starts_with(&prefix) {
                        self.pinned_file(&node, file, None, Relation::Evidence);
                    }
                }
                ExternalProof::Lake {
                    project: node,
                    module: module.dotted(),
                    theorem: theorem.dotted(),
                    refute,
                }
            }
        }
    }

    // A condition's theory formal is bound at the claim site. Its member
    // reads are specific to that application, not to all uses of the condition.
    fn condition_members(&mut self, id: &str, theory: &ResolvedTheory, condition: &Expr) {
        let callee = match &condition.kind {
            ExprKind::Call { callee, .. } | ExprKind::Name(callee) => callee,
            _ => return,
        };
        let Some(c) = self.p.conditions.get(&callee.dotted()) else {
            return;
        };
        let (formals, scalars): (Vec<_>, Vec<_>) = c
            .params
            .iter()
            .partition(|p| matches!(&p.ty, Type::Named { name, .. } if name.text == "Theory"));
        let mut locals = scalars.iter().map(|p| p.name.text.as_str()).collect();
        ast::proposition_names(&c.body, &mut locals, None, &mut |path, _| {
            if let [owner, member] = path.segments.as_slice()
                && formals.iter().any(|p| p.name.text == owner.text)
                && theory.origins.contains_key(&member.text)
            {
                self.edge(
                    id,
                    &self.member(&theory.name, &member.text),
                    Relation::Reads,
                    Some(path.span),
                );
            }
        });
    }

    fn ledger(&mut self, key: &str, ledger: &AssumptionLedger) {
        let from = self.id(key);
        for premise in ledger.assumptions.values() {
            let id = if self.p.assumptions.contains_key(&premise.id) {
                self.id(&premise.id)
            } else {
                let id = self.case_for(key).map_or_else(
                    || format!("premise:{}", premise.id),
                    |name| format!("premise:{name}/{}", premise.id),
                );
                self.node(
                    &id,
                    &premise.id,
                    None,
                    Detail::Assumption {
                        category: premise.kind,
                        statement: premise.statement.clone(),
                        states: None,
                        generated: true,
                    },
                    None,
                );
                id
            };
            self.edge(&from, &id, Relation::Ledger, None);
            if let Some(proof) = &premise.discharged_by {
                self.edge(&from, &self.id(&proof.claim), Relation::Evidence, None);
            }
        }
    }

    fn judges(&mut self, id: &str, judges: &[Spanned<ast::Judge>], locals: &[&str]) -> Vec<Judge> {
        use ast::Judge as J;
        let mut result = Vec::new();
        for judge in judges {
            match &judge.node {
                J::At(bindings) | J::Witness(bindings) => {
                    let witness = matches!(judge.node, J::Witness(_));
                    for binding in bindings {
                        for expr in binding.value.exprs() {
                            self.global(
                                id,
                                expr,
                                if witness {
                                    Relation::Witness
                                } else {
                                    Relation::Binding
                                },
                            );
                        }
                        let name = binding.name.text.clone();
                        let value = match &binding.value {
                            BindingValue::Exact(expr) => Binding::Point {
                                expression: text(expr),
                            },
                            BindingValue::Interval { lo, hi } => Binding::Interval(Bounds {
                                lo: text(lo),
                                hi: text(hi),
                            }),
                        };
                        result.push(if witness {
                            Judge::Witness { name, value }
                        } else {
                            Judge::At { name, value }
                        });
                    }
                }
                J::Accept(expr) => {
                    self.expr(id, expr, Lexical::default(), locals, Relation::Threshold);
                    result.push(Judge::Accept {
                        expression: text(expr),
                    });
                }
                J::Assuming(paths) => result.push(Judge::Assuming {
                    premises: self.paths(id, paths, Relation::Assumes),
                }),
                J::Expect { class, detail, by } => result.push(Judge::Expect {
                    class: class.text.clone(),
                    detail: detail.as_ref().map(|d| d.text.clone()),
                    by: by.iter().map(Path::dotted).collect(),
                }),
            }
        }
        result
    }

    fn correlations(&mut self, id: &str, observed: &[Path], model: Option<String>) {
        let mut keys: Vec<_> = observed.iter().map(Path::dotted).collect();
        keys.extend(model.filter(|m| self.p.observables.contains_key(m)));
        for (i, a) in keys.iter().enumerate() {
            for b in &keys[..i] {
                if let Some((name, _)) = self.p.correlation(a, b) {
                    self.edge(id, &self.id(name), Relation::Correlation, None);
                }
            }
        }
    }

    fn comparison(&mut self, cmp: &ResolvedCompare, routed: bool) {
        let id = self.id(&cmp.name);
        self.paths(
            &id,
            &cmp.observed,
            if routed {
                Relation::Routed
            } else {
                Relation::Observes
            },
        );
        self.global(&id, &cmp.model, Relation::Model);
        self.correlations(&id, &cmp.observed, Some(cmp.model_name()));
        let mut parameters_read = BTreeSet::new();
        let error = match compare_plan(self.p, Some(self.program), cmp) {
            Some(Ok(plan)) => {
                self.plan(&plan, Some(&id));
                if let Some(t) = plan.theory {
                    self.edge(
                        &id,
                        &self.id(&t.name),
                        Relation::Model,
                        Some(cmp.model.span),
                    );
                    for name in plan.parameters_read() {
                        self.edge(&id, &self.member(&t.name, name), Relation::Parameter, None);
                        parameters_read.insert(name.to_owned());
                    }
                }
                None
            }
            Some(Err(error)) => {
                if let plumb_evaluate::roles::PlanError::Ambiguous { owners, .. } = &error {
                    for owner in owners {
                        self.edge(
                            &id,
                            &self.id(owner),
                            Relation::Candidate,
                            Some(cmp.model.span),
                        );
                    }
                }
                Some(plan_error(error))
            }
            None => None,
        };
        for owner in graph::empirical_projections(self.program, cmp).into_keys() {
            self.edge(&id, &self.id(owner), Relation::EmpiricalInput, None);
        }
        let stats = cmp.accept_statistic_names();
        let locals: Vec<_> = stats.iter().map(String::as_str).collect();
        let judges = self.judges(&id, &cmp.judges, &locals);
        if !routed {
            self.declare(
                &cmp.name,
                cmp.name_span,
                Detail::Comparison {
                    checker: cmp.method.name.text.clone(),
                    model: text(&cmp.model),
                    judges,
                    parameters_read,
                    plan_error: error,
                },
                None,
            );
        }
    }

    fn fit(&mut self, key: &str, fit: &ResolvedFit) {
        let id = self.id(key);
        let f = &fit.decl;
        self.paths(&id, &f.observed, Relation::Observes);
        self.correlations(&id, &f.observed, None);
        self.path(&id, &f.model, Relation::Design);
        if let Some(offset) = &f.offset {
            self.global(&id, offset, Relation::Reads);
        }
        let judges = self.judges(&id, &f.judges, &[f.parameter_name(), "chi2", "dof"]);
        let mut clauses = Vec::new();
        for clause in &f.clauses {
            let bound = |build: &mut Self, bounds: &(Expr, Expr)| {
                build.global(&id, &bounds.0, Relation::Validity);
                build.global(&id, &bounds.1, Relation::Validity);
                Bounds::new(bounds)
            };
            clauses.push(match &clause.node {
                Clause::Pin(parameters, source) => FitClause::Pin {
                    parameters: parameters.iter().map(|p| p.text.clone()).collect(),
                    source: self.path(&id, source, Relation::Pin),
                },
                Clause::Free(name, domain) => FitClause::Free {
                    name: name.text.clone(),
                    domain: domain.as_ref().map(|b| bound(self, b)),
                },
                Clause::Valid(name, domain) => FitClause::Valid {
                    name: name.text.clone(),
                    domain: bound(self, domain),
                },
                Clause::Defect(e) => {
                    self.global(&id, e, Relation::Validity);
                    FitClause::Defect { bound: text(e) }
                }
                Clause::Projected {
                    basis,
                    rounding,
                    discard_contrasts,
                } => {
                    if let Some(e) = rounding {
                        self.global(&id, e, Relation::Validity);
                    }
                    FitClause::Projected {
                        basis: self.path(&id, basis, Relation::Projection),
                        rounding: rounding.as_ref().map(text),
                        discard_contrasts: *discard_contrasts,
                    }
                }
                Clause::Emit(entries) => {
                    let mut outputs = Vec::new();
                    for e in entries {
                        let name = format!("{key}.{}", e.label.text);
                        let output = self.id(&name);
                        let mut q = self.observable_quantity(&name);
                        self.expression(&mut q, &e.expr, None, false);
                        self.expr(
                            &output,
                            &e.expr,
                            Lexical::default(),
                            &[f.parameter_name()],
                            Relation::Reads,
                        );
                        self.node(
                            &output,
                            &name,
                            Some(e.label.span),
                            Detail::FitOutput {
                                fit: id.clone(),
                                members: Vec::new(),
                            },
                            Some(q),
                        );
                        self.edge(&output, &id, Relation::EmittedBy, Some(e.label.span));
                        outputs.push(output);
                    }
                    FitClause::Emit { outputs }
                }
                Clause::View(label, ids) => {
                    let name = format!("{key}.{}", label.text);
                    let output = self.id(&name);
                    let members = ids
                        .iter()
                        .map(|member| {
                            let target = self.id(&format!("{key}.{}", member.text));
                            self.edge(&output, &target, Relation::Reads, Some(member.span));
                            target
                        })
                        .collect();
                    let q = self.observable_quantity(&name);
                    self.node(
                        &output,
                        &name,
                        Some(label.span),
                        Detail::FitOutput {
                            fit: id.clone(),
                            members,
                        },
                        Some(q),
                    );
                    self.edge(&output, &id, Relation::EmittedBy, Some(label.span));
                    FitClause::View { output }
                }
            });
        }
        let q = self
            .p
            .observables
            .contains_key(key)
            .then(|| self.observable_quantity(key));
        self.declare(
            key,
            f.name.span,
            Detail::Fit {
                checker: f.method.name.text.clone(),
                binder: f.parameter_name().to_owned(),
                offset: f.offset.as_ref().map(text),
                clauses,
                judges,
            },
            q,
        );
    }

    fn scopes(&mut self) {
        for (key, scope) in &self.p.scopes {
            let id = self.id(key);
            let mut policies = Vec::new();
            for entry in &scope.entries {
                let Some(block) = scope.obligation_id(&entry.node) else {
                    if let ScopeEntry::Policy(policy) = &entry.node {
                        policies.push(policy.text());
                        match policy {
                            ScopePolicy::Baseline(path) => {
                                self.path(&id, path, Relation::Policy);
                            }
                            ScopePolicy::Allow(paths) | ScopePolicy::ShareWitness(paths) => {
                                self.paths(&id, paths, Relation::Policy);
                            }
                            _ => {}
                        }
                    }
                    continue;
                };
                let node = self.id(&block);
                self.edge(&id, &node, Relation::Contains, Some(entry.span));
                if let ScopeEntry::AuditBlock {
                    name,
                    observed,
                    accept,
                    replacements,
                    ..
                } = &entry.node
                {
                    let stats = &["chi2", "dof", "alpha"];
                    self.edge(&node, &id, Relation::Policy, Some(name.span));
                    if !self.p.compares.contains_key(&block) {
                        self.node(
                            &node,
                            &block,
                            Some(name.span),
                            Detail::ScopeBlock {
                                accept: accept.iter().map(text).collect(),
                            },
                            None,
                        );
                        self.paths(&node, observed, Relation::Observes);
                        for expr in accept {
                            self.expr(&node, expr, Lexical::default(), stats, Relation::Threshold);
                        }
                    }
                    for budget in replacements {
                        self.paths(&node, &budget.observed, Relation::Replacement);
                        self.expr(
                            &node,
                            &budget.accept,
                            Lexical::default(),
                            stats,
                            Relation::Threshold,
                        );
                    }
                }
            }
            for (block, after) in scope.dependencies() {
                self.paths(&self.id(&block), after, Relation::After);
            }
            self.declare(key, scope.name_span, Detail::Scope { policies }, None);
        }
    }

    fn audit(&mut self, parsed: &ParsedProgram, audit: &Audit<'_>) -> Option<Id> {
        use ast::ExperimentClause as Clause;
        let (item, theory, scope, experiment) = parsed
            .entry_modules
            .iter()
            .flat_map(|m| &m.items)
            .find_map(|i| match &i.kind {
                ItemKind::Audit {
                    theory,
                    scope,
                    experiment,
                } if experiment.as_ref().map(|e| e.name.text.as_str()) == self.case => {
                    Some((i, theory, scope, experiment))
                }
                _ => None,
            })?;
        let name = self.case.unwrap_or("audit");
        let id = format!("audit:{name}");
        let mut published_fit = None;
        let mut witness = None;
        if let Some(experiment) = experiment {
            for clause in &experiment.clauses {
                match &clause.node {
                    Clause::Witness { path, sha256 } => {
                        let data = format!("data:{}", path.value);
                        self.node(
                            &data,
                            &path.value,
                            Some(path.span),
                            Detail::Data {
                                path: path.value.clone(),
                                sha256: Some(sha256.value.clone()),
                            },
                            None,
                        );
                        self.edge(&id, &data, Relation::Witness, Some(path.span));
                        witness = Some((data, path.span));
                    }
                    Clause::Fix(param, expr) => {
                        self.edge(
                            &id,
                            &self.member(audit.theory, &param.text),
                            Relation::Binding,
                            Some(param.span),
                        );
                        self.global(&id, expr, Relation::Binding);
                    }
                    Clause::Published(p) => {
                        published_fit = Some(p.text.clone());
                    }
                    Clause::Free(param) => {
                        self.edge(
                            &id,
                            &self.member(audit.theory, &param.text),
                            Relation::Parameter,
                            Some(param.span),
                        );
                    }
                }
            }
        }
        let fixed = audit.fixed.cloned().unwrap_or_default();
        let free = self
            .p
            .theories
            .get(audit.theory)?
            .params
            .iter()
            .map(|p| p.name.text.clone())
            .filter(|p| !fixed.contains_key(p))
            .collect();
        let theory_id = self.id(audit.theory);
        let scope_id = self.id(audit.scope);
        self.edge(&id, &theory_id, Relation::Model, Some(theory.span));
        self.edge(&id, &scope_id, Relation::Policy, Some(scope.span));
        self.node(
            &id,
            name,
            Some(experiment.as_ref().map_or(item.span, |e| e.name.span)),
            Detail::Audit {
                theory: theory_id,
                scope: scope_id,
                fixed,
                free,
                published_fit,
            },
            None,
        );
        for key in audit::scope_obligations(self.p) {
            let block = self.id(&key);
            self.edge(&id, &block, Relation::Checks, None);
            if let Some((data, span)) = &witness
                && self.p.is_scope_block(&key)
                && audit.witness.is_some()
            {
                self.edge(&block, data, Relation::Witness, Some(*span));
            }
        }
        Some(id)
    }
}
