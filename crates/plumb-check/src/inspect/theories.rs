use super::quantities::arguments;
use super::*;
use plumb_evaluate::roles::{ModelRef, Owner, Plan, PlanError, bridges_of};
use plumb_syntax::ast::{Arm, Def, Ident};
use plumb_syntax::ir::{ResolvedBridge, ResolvedReduction};

pub(super) fn plan_error(error: PlanError) -> String {
    match error {
        PlanError::Missing { detail, .. } | PlanError::Ambiguous { detail, .. } => detail,
    }
}

impl Bounds {
    pub(super) fn new((lo, hi): &(Expr, Expr)) -> Self {
        Self {
            lo: text(lo),
            hi: text(hi),
        }
    }
}

fn binders(arm: &Arm) -> Vec<String> {
    arm.binders.iter().map(|b| b.text.clone()).collect()
}

fn lexical(theory: &ResolvedTheory) -> Lexical<'_> {
    Lexical {
        theory: Some(theory),
        owner: None,
    }
}

impl<'a> Build<'a> {
    // First-order copies keep the original declaration token, even when a
    // global function is applied to a theory member in the caller's scope.
    pub(super) fn templates(&mut self) {
        let generic = |d: &Def| d.params.iter().any(|p| p.ty.is_function());
        for (key, def) in &self.p.defs {
            if generic(&def.def) {
                self.templates
                    .insert((None, def.def.name.span), self.id(key));
            }
        }
        for t in self.p.theories.values() {
            for (key, def) in &t.defs {
                if generic(def) {
                    self.templates
                        .insert((Some(&t.name), def.name.span), self.member(&t.name, key));
                }
            }
        }
    }

    pub(super) fn theories(&mut self) {
        for (key, b) in &self.p.bridges {
            let Some(theory) = graph::bridge_theory(self.p, b) else {
                continue;
            };
            let id = self.declare(
                key,
                b.name_span,
                Detail::Bridge {
                    theory: self.id(&theory.name),
                    grants: self.ids(&b.grants),
                },
                None,
            );
            self.edge(
                &self.id(&theory.name),
                &id,
                Relation::Contains,
                Some(b.name_span),
            );
            if let Some(mixin) = &b.mixin {
                self.edge(&id, &self.id(mixin), Relation::Includes, Some(b.span));
            }
        }
        for r in self.p.reductions.values() {
            self.rule(r);
        }
        for t in self.p.theories.values() {
            let id = self.declare(&t.name, t.name_span, Detail::Theory, None);
            let extends = t.extends.as_ref().map(|(name, span)| {
                let parent = self.id(name);
                self.edge(&id, &parent, Relation::Extends, Some(*span));
                parent
            });
            self.paths(&id, &t.relaxations, Relation::Relaxes);
            let mut theory = Theory {
                id: id.clone(),
                name: symbol_id(self.p, &t.name).1,
                extends,
                variant: t.variant,
                parameters: Vec::new(),
                definitions: Vec::new(),
                predictions: Vec::new(),
                constraints: Vec::new(),
                assumes: self.paths(&id, &t.grants, Relation::Assumes),
                relaxed: t.relaxed.iter().map(|n| self.id(n)).collect(),
                without: self.paths(&id, &t.without, Relation::Withdraws),
                premises: BTreeSet::new(),
                unresolved: BTreeMap::new(),
            };
            for param in &t.params {
                let member = self.origin(t, &param.name);
                let node = &member.node;
                self.node(
                    node,
                    &format!("{}.{}", t.name, param.name.text),
                    Some(param.name.span),
                    Detail::Parameter {
                        domain: param.bounds.as_ref().map(Bounds::new),
                        backend: param.backend.as_deref().map(text),
                    },
                    Some(Quantity::typed(&self.p.units, &param.ty)),
                );
                self.member_names(t, &param.name.text, node);
                self.units(node, &param.ty);
                if let Some((lo, hi)) = &param.bounds {
                    self.global(node, lo, Relation::Validity);
                    self.global(node, hi, Relation::Validity);
                }
                if let Some(backend) = &param.backend {
                    self.expr(node, backend, lexical(t), &[], Relation::Evidence);
                }
                theory.parameters.push(member);
            }
            for (key, def) in &t.defs {
                if self.definition(key, def, Some(t)) {
                    theory.definitions.push(self.origin(t, &def.name));
                }
            }
            for constraint in &t.constraints {
                let declared_by = self.id(&constraint.origin);
                let name = format!("{}::where.{}", constraint.origin, constraint.ordinal);
                let node = format!("{id}/constraint/{declared_by}/{}", constraint.ordinal);
                let span = constraint.predicate.span;
                self.node(
                    &node,
                    &name,
                    Some(span),
                    Detail::Constraint {
                        predicate: text(&constraint.predicate),
                        declared_by,
                    },
                    None,
                );
                self.expr(
                    &node,
                    &constraint.predicate,
                    lexical(t),
                    &[],
                    Relation::Validity,
                );
                self.edge(&id, &node, Relation::Validity, Some(span));
                theory.constraints.push(node);
            }
            self.predictions(t, &mut theory);
            self.index.theories.entry(id).or_insert(theory);
        }
    }

    fn member_names(&mut self, t: &ResolvedTheory, name: &str, id: &str) {
        let (module, original) = symbol_id(self.p, &t.name);
        self.bind(id, &format!("{}.{name}", t.name));
        if module != ENTRY {
            self.bind(id, &format!("{module}.{original}.{name}"));
        }
        if let Some(node) = self.index.nodes.get_mut(id) {
            node.aliases.insert(name.to_owned());
            node.aliases.insert(format!("{original}.{name}"));
        }
    }

    fn origin(&mut self, t: &ResolvedTheory, name: &Ident) -> Member {
        let node = self.member(&t.name, &name.text);
        let owner = t.origins.get(&name.text).unwrap_or(&t.name);
        let inherited = self.id(owner) != self.id(&t.name);
        let mixin = t.member_mixins.get(&name.text);
        let overrides = t
            .extends
            .as_ref()
            .and_then(|(base, _)| {
                self.p
                    .theories
                    .get(base)
                    .filter(|b| b.origins.contains_key(&name.text))
                    .map(|_| self.member(base, &name.text))
            })
            .or_else(|| {
                t.overridden_mixin_members
                    .get(&name.text)
                    .map(|m| self.id(&m.mixin))
            });
        self.edge(
            &self.id(&t.name),
            &node,
            Relation::Contains,
            Some(name.span),
        );
        if let Some(m) = mixin {
            self.edge(&node, &self.id(&m.mixin), Relation::Includes, Some(m.site));
        }
        if inherited {
            self.edge(
                &node,
                &self.member(owner, &name.text),
                Relation::Inherits,
                Some(name.span),
            );
        } else if let Some(base) = &overrides {
            self.edge(&node, base, Relation::Overrides, Some(name.span));
        }
        Member {
            name: name.text.clone(),
            node,
            declared_by: self.id(owner),
            mixin: mixin.map(|m| self.id(&m.mixin)),
            status: if inherited {
                Inheritance::Inherited
            } else if overrides.is_some() {
                Inheritance::Overridden
            } else {
                Inheritance::Declared
            },
            overrides: if inherited { None } else { overrides },
        }
    }

    pub(super) fn definition(
        &mut self,
        key: &str,
        d: &Def,
        theory: Option<&ResolvedTheory>,
    ) -> bool {
        let mut q =
            d.ty.as_ref()
                .map(|ty| Quantity::typed(&self.p.units, ty))
                .unwrap_or_default();
        let dim_key = (
            theory.map_or_else(String::new, |t| t.name.clone()),
            key.to_owned(),
        );
        if let Some(dim) = self.prepared.def_dims.get(&dim_key) {
            q.dimension = Some(dim.clone());
        }
        self.expression(
            &mut q,
            &d.body,
            theory,
            d.params.is_empty() && d.guard.is_none(),
        );
        let template = self
            .templates
            .get(&(theory.map(|t| t.name.as_str()), d.name.span))
            .or_else(|| self.templates.get(&(None, d.name.span)))
            .filter(|_| !d.params.iter().any(|p| p.ty.is_function()))
            .cloned();
        let detail = Detail::Definition {
            theory: theory.map(|t| self.id(&t.name)),
            specialization_of: template.clone(),
            parameters: arguments(&d.params),
            valid_when: d.guard.as_ref().map(text),
            fixed: d.fixed.as_ref().map(|f| Fixed {
                source: self.id(&f.source.dotted()),
                premise: self.id(&f.premise.dotted()),
            }),
        };
        let id = if let Some(t) = theory {
            let id = self.member(&t.name, key);
            self.node(
                &id,
                &format!("{}.{key}", t.name),
                Some(d.name.span),
                detail,
                Some(q),
            );
            self.member_names(t, key, &id);
            id
        } else {
            self.declare(key, d.name.span, detail, Some(q))
        };
        if let Some(f) = &d.fixed {
            self.path(&id, &f.source, Relation::FixedInput);
            self.path(&id, &f.premise, Relation::Assumes);
        }
        for ty in d.ty.iter().chain(d.params.iter().map(|p| &p.ty)) {
            self.units(&id, ty);
        }
        let locals: Vec<_> = d.params.iter().map(|p| p.name.text.as_str()).collect();
        let lex = Lexical {
            theory,
            owner: None,
        };
        self.expr(&id, &d.body, lex, &locals, Relation::Reads);
        if let Some(guard) = &d.guard {
            self.expr(&id, guard, lex, &locals, Relation::Validity);
        }
        if let Some(source) = template {
            self.edge(&id, &source, Relation::Specializes, Some(d.name.span));
            return false;
        }
        true
    }

    pub(super) fn prediction_id(&self, t: &ResolvedTheory, b: &ResolvedBridge, role: &str) -> Id {
        format!(
            "{}/predict/{}/{}",
            self.id(&t.name),
            self.id(&b.name),
            self.id(role)
        )
    }

    fn predictions(&mut self, t: &ResolvedTheory, out: &mut Theory) {
        let chain = self.p.theory_chain(t);
        let mut by_role = BTreeMap::<_, Vec<_>>::new();
        for level in chain {
            for b in bridges_of(self.p, level) {
                for arm in &b.arms {
                    by_role
                        .entry(arm.label.dotted())
                        .or_default()
                        .push((level, b, arm));
                }
            }
        }
        for (role, candidates) in by_role {
            let plan = match Plan::for_model(
                self.program,
                ModelRef::Theory(t),
                std::slice::from_ref(&role),
            ) {
                Ok(plan) => plan,
                Err(error) => {
                    out.unresolved.insert(role.clone(), plan_error(error));
                    for (_, b, arm) in candidates.iter().filter(|(level, ..)| level.name == t.name)
                    {
                        self.prediction(t, b, arm, &[]);
                    }
                    continue;
                }
            };
            let (level, b, arm) = candidates[0];
            let node = self.prediction_id(t, b, &role);
            self.plan(&plan, None);
            let inherited = self.id(&level.name) != out.id;
            let overrides = (!inherited)
                .then(|| candidates.get(1))
                .flatten()
                .map(|(parent, b, _)| self.prediction_id(parent, b, &role));
            let status = if inherited {
                self.edge(
                    &node,
                    &self.prediction_id(level, b, &role),
                    Relation::Inherits,
                    Some(arm.label.span),
                );
                Inheritance::Inherited
            } else if let Some(base) = &overrides {
                self.edge(&node, base, Relation::Overrides, Some(arm.label.span));
                Inheritance::Overridden
            } else {
                Inheritance::Declared
            };
            out.predictions.push(Member {
                name: role,
                node,
                status,
                declared_by: self.id(&level.name),
                mixin: b.mixin.as_deref().map(|m| self.id(m)),
                overrides,
            });
        }
    }

    fn arm_quantity(&mut self, id: &str, arm: &Arm, theory: Option<&ResolvedTheory>) -> Quantity {
        let role = arm.label.dotted();
        let mut q = self
            .p
            .roles
            .get(&role)
            .map(|r| Quantity::typed(&self.p.units, &r.ty))
            .unwrap_or_default();
        q.role = Some(self.path(id, &arm.label, Relation::Role));
        self.expression(
            &mut q,
            &arm.body,
            theory,
            arm.binders.is_empty() && theory.is_some(),
        );
        q
    }

    fn prediction(
        &mut self,
        t: &ResolvedTheory,
        b: &ResolvedBridge,
        arm: &Arm,
        grants: &[&Path],
    ) -> Id {
        let role = arm.label.dotted();
        let id = self.prediction_id(t, b, &role);
        if self.index.nodes.contains_key(&id) {
            return id;
        }
        let bridge = self.id(&b.name);
        let theory = self.id(&t.name);
        let q = self.arm_quantity(&id, arm, Some(t));
        let shifts = arm
            .shared
            .iter()
            .map(|s| {
                self.global(&id, &s.along, Relation::Shared);
                Shift {
                    systematic: self.path(&id, &s.systematic, Relation::Shared),
                    along: text(&s.along),
                }
            })
            .collect();
        let grants = grants
            .iter()
            .map(|g| self.path(&id, g, Relation::Assumes))
            .collect();
        self.edge(&id, &bridge, Relation::Maps, Some(arm.label.span));
        self.edge(&theory, &id, Relation::Produces, Some(arm.label.span));
        let name = format!("{}.{role}", t.name);
        self.node(
            &id,
            &name,
            Some(arm.label.span),
            Detail::Prediction {
                bridge,
                theory,
                binders: binders(arm),
                grants,
                shifts,
            },
            Some(q),
        );
        if !self.p.bridges.contains_key(&name) {
            self.bind(&id, &name);
        }
        let locals = arm
            .binders
            .iter()
            .map(|b| b.text.as_str())
            .collect::<Vec<_>>();
        self.expr(&id, &arm.body, lexical(t), &locals, Relation::Reads);
        id
    }

    fn rule(&mut self, rule: &ResolvedReduction) {
        let id = self.id(&rule.name);
        let inputs = self.paths(&id, &rule.inputs, Relation::Role);
        let requires = self.paths(&id, &rule.requires, Relation::Requires);
        let grants = self.paths(&id, &rule.grants, Relation::Assumes);
        let valid_when = rule
            .valid_when
            .iter()
            .map(|e| {
                self.global(&id, e, Relation::Validity);
                text(e)
            })
            .collect();
        self.declare(
            &rule.name,
            rule.name_span,
            Detail::Rule {
                inputs,
                requires,
                grants,
                valid_when,
            },
            None,
        );
        for arm in &rule.arms {
            let role = arm.label.dotted();
            let node = format!("{id}/arm/{}", self.id(&role));
            let q = self.arm_quantity(&node, arm, None);
            self.node(
                &node,
                &format!("{}.{role}", rule.name),
                Some(arm.label.span),
                Detail::RuleArm {
                    rule: id.clone(),
                    binders: binders(arm),
                },
                Some(q),
            );
            self.edge(&node, &id, Relation::Reduces, Some(arm.label.span));
            let locals = arm
                .binders
                .iter()
                .map(|b| b.text.as_str())
                .collect::<Vec<_>>();
            self.expr(
                &node,
                &arm.body,
                Lexical::default(),
                &locals,
                Relation::Reads,
            );
        }
    }

    pub(super) fn plan<'p>(&mut self, plan: &Plan<'p>, comparison: Option<&str>) {
        let Some(t) = plan.theory else { return };
        let mut selected = BTreeMap::new();
        let grants = plan.grants();
        for owner in plan.owners() {
            for arm in plan.arms_of(owner) {
                let role = arm.label.dotted();
                let (node, kind) = match owner {
                    Owner::Bridge(b) => {
                        let effective = grants
                            .iter()
                            .filter(|(_, by)| *by == b.name)
                            .map(|(grant, _)| *grant)
                            .collect::<Vec<_>>();
                        (self.prediction(t, b, arm, &effective), Relation::Predicts)
                    }
                    Owner::Reduction(r) => {
                        let rule = self.id(&r.name);
                        let template = format!("{rule}/arm/{}", self.id(&role));
                        let id = format!("{}/via/{template}", self.id(&t.name));
                        let q = self.arm_quantity(&id, arm, None);
                        self.node(
                            &id,
                            &format!("{} via {}.{role}", t.name, r.name),
                            Some(arm.label.span),
                            Detail::RuleArm {
                                rule,
                                binders: binders(arm),
                            },
                            Some(q),
                        );
                        self.edge(&id, &template, Relation::Reduces, Some(arm.label.span));
                        (id, Relation::Reduces)
                    }
                };
                if let Some(cmp) = comparison {
                    self.edge(cmp, &node, kind, Some(arm.label.span));
                    for locals in plan.arm_locals(arm) {
                        if locals.len() != arm.binders.len() {
                            let lex = if matches!(owner, Owner::Bridge(_)) {
                                lexical(t)
                            } else {
                                Lexical::default()
                            };
                            self.expr(cmp, &arm.body, lex, &locals, Relation::Reads);
                        }
                    }
                }
                selected.insert(role, (node, owner, arm));
            }
        }
        for (id, owner, arm) in selected.values() {
            let mut link = |role: &str, span| {
                if let Some((to, _, _)) = selected.get(role) {
                    self.edge(id, to, Relation::Reads, Some(span));
                }
            };
            ast::expression_names(&arm.body, &mut Vec::new(), false, &mut |path, _| {
                if let Some(role) = path.role_ref() {
                    link(role, path.span);
                }
            });
            if let Owner::Reduction(rule) = owner {
                for input in &rule.inputs {
                    link(&input.dotted(), input.span);
                }
            }
        }
    }
}
