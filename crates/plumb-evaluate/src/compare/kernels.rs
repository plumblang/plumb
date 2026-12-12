use super::*;
use crate::num::interval_bits;
use std::ops::Range;

impl<'a> Kernel<'a> {
    pub(super) fn gaussian(
        &mut self,
        ctx: &Ctx<'_>,
        runs: &[ObsRun],
        model: &Model<'a>,
    ) -> Run<Outcome> {
        let total: usize = runs.iter().map(|r| r.selected.len()).sum();
        if total == 0 {
            return failed("no rows survive the selection");
        }
        let model_run = if let Model::Observable(o) = model {
            let r = self.forward(ctx, o, false)?;
            self.evaluated_model = Some(o);
            self.check_validity(ctx, o, &r, None, true)?;
            self.gate_upstream_validity(ctx, o)?;
            Some(r)
        } else {
            None
        };
        let joint = match &model_run {
            Some(m) => correlated::residual(self.prog, ctx, self.memo, &runs[0], m)?,
            None => correlated::assemble(self.prog, ctx, runs)?,
        };
        if (total > 64 && joint.is_some())
            || validated::needed(runs)
            || model_run
                .as_ref()
                .is_some_and(|r| validated::needed(std::slice::from_ref(r)))
        {
            return self.validated_gaussian(ctx, runs, model, model_run.as_ref(), joint);
        }
        if total > 64
            && let Model::Plan(plan) = model
            && plan.producers().all(|(_, p)| p.arm.shared.is_empty())
            && runs.iter().all(|r| {
                matches!(r.noise, Noise::Sigma(_))
                    && r.prims.is_empty()
                    && r.shared.is_empty()
                    && r.boxes.is_empty()
            })
        {
            let mut chi2 = Real::int(0);
            for run in runs {
                let Noise::Sigma(sigmas) = &run.noise else {
                    unreachable!()
                };
                let predicted = self.plan_predictions(ctx, run, plan)?;
                self.gate_validity(ctx, run, Some(&predicted))?;
                require_uncertainty(&run.unspecified_uncertainty)?;
                for (&i, pred) in run.selected.iter().zip(predicted) {
                    let sigma = &sigmas[i];
                    if !sigma.lo().is_positive() {
                        return Err(Halt::Blocked(
                            RefusalReason::NonPositiveDefiniteCovariance,
                            None,
                            format!("Gaussian sigma on row {i} is not certified positive"),
                        ));
                    }
                    let pull = run.vals[i]
                        .sub(&pred)
                        .div(sigma)
                        .ok_or_else(|| Halt::Failed("invalid sigma".into()))?;
                    chi2 = chi2.add(&pull.sq());
                }
            }
            self.put("chi2", &chi2);
            let mut locals = Env::from([("chi2".to_string(), V::new(chi2.clone()))]);
            if let Some(pull) = chi2.pow_rat(1, 2) {
                locals.insert("pull".into(), V::new(pull));
            }
            let record = self.record(runs, model, "chi2", real_value(&chi2), "1", None);
            return self.gaussian_verdict(ctx, &locals, total, None, record);
        }
        let mut r: Vec<Real> = Vec::with_capacity(total);
        let correlated = joint.is_some();
        let mut cov = joint.unwrap_or_else(|| CovSandwich::zeros(total));
        if correlated && ldlt_factor(&cov.lo).is_none() {
            return Err(Halt::Blocked(
                RefusalReason::NonPositiveDefiniteCovariance,
                None,
                "joint statistical covariance is not positive definite".into(),
            ));
        }
        let mut boxes: Vec<BoxTerm> = Vec::new();
        let mut box_pi: Vec<i32> = Vec::new();
        let mut shared: BTreeMap<String, Vec<Q>> = BTreeMap::new();
        let mut single = None;
        let mut offset = 0;
        for run in runs {
            let pred = self.predictions(ctx, run, model)?;
            let (preds, mcov) = (&pred.vals, &pred.cov);
            self.gate_validity(ctx, run, Some(preds))?;
            require_uncertainty(&run.unspecified_uncertainty)?;
            require_uncertainty(&pred.unspecified_uncertainty)?;
            let sel = &run.selected;
            let m = sel.len();
            for (a, &i) in sel.iter().enumerate() {
                r.push(run.vals[i].sub(&preds[a]));
            }
            gate_primitive_spd(run)?;
            if !correlated && let Some(ocov) = covariance_block(&run.noise, sel, &q_one())? {
                cov.add_block(&ocov, offset);
            }
            if !correlated {
                cov.add_block(mcov, offset);
            }
            // The residual is observation minus model, so the model's own systematics enter negated.
            let signed_shared = run
                .shared
                .iter()
                .map(|(key, col)| (key, col, false))
                .chain(pred.shared.iter().map(|(key, col)| (key, col, true)));
            for (key, col, negate) in signed_shared {
                let joint = shared
                    .entry(key.clone())
                    .or_insert_with(|| vec![q_zero(); total]);
                for (a, &i) in sel.iter().enumerate() {
                    if negate {
                        joint[offset + a] -= &col[i];
                    } else {
                        joint[offset + a] += &col[i];
                    }
                }
            }
            let signed_boxes = run
                .boxes
                .iter()
                .map(|bx| (bx, false))
                .chain(pred.boxes.iter().map(|bx| (bx, true)));
            for (bx, negate) in signed_boxes {
                // A shared bounded systematic pools by canonical symbol: one box coordinate across terms,
                // in coherent units (powers of pi kept exact) so rows in different units shift by the same amount.
                let at = match boxes.iter().position(|b| b.key == bx.key) {
                    Some(at) => at,
                    None => {
                        boxes.push(BoxTerm {
                            key: bx.key.clone(),
                            label: bx.label.clone(),
                            bound: bx.bound.as_ref().map(|b| b * &run.scale.exact),
                            inner_fraction: bx.inner_fraction.clone(),
                            strict: bx.strict,
                            weights: vec![q_zero(); total],
                        });
                        box_pi.push(run.scale.pi_pow);
                        boxes.len() - 1
                    }
                };
                if run.scale.exact.is_zero() {
                    return failed("unit scale is zero");
                }
                if box_pi[at] != run.scale.pi_pow {
                    return failed(format!(
                        "`{}` pools rows whose units differ by a transcendental factor of pi",
                        bx.label
                    ));
                }
                if bx.inner_fraction < boxes[at].inner_fraction {
                    boxes[at].inner_fraction.clone_from(&bx.inner_fraction);
                }
                for (a, &i) in sel.iter().enumerate() {
                    let w = &bx.weights[i] / &run.scale.exact;
                    if negate {
                        boxes[at].weights[offset + a] -= w;
                    } else {
                        boxes[at].weights[offset + a] += w;
                    }
                }
            }
            if runs.len() == 1 && run.rows.len() == 1 && m == 1 {
                single = Some((preds[0].clone(), r[0].clone()));
            }
            offset += m;
        }
        for col in shared.values() {
            cov.add_outer(col);
        }
        let single = single.map(|(pred, res)| {
            (
                pred,
                res,
                Real::from_interval(Interval::new(
                    cov.lo[0][0].clone(),
                    cov.upper()[0][0].clone(),
                )),
            )
        });
        if let Some((pred, res, _)) = &single {
            self.put("predicted", pred);
            self.put("residual", res);
        }
        let factor = |matrix: &Matrix| {
            ldlt_factor(matrix)
                .map(|(l, d)| Ldlt::new(l, d))
                .ok_or_else(|| {
                    Halt::Blocked(
                        RefusalReason::NonPositiveDefiniteCovariance,
                        None,
                        "the covariance has no LDL^T factorisation with a positive diagonal".into(),
                    )
                })
        };
        let f = factor(&cov.lo)?;
        let lower = cov.hi.as_ref().map(factor).transpose()?;

        let mut active = Vec::new();
        let mut free = Vec::new();
        let mut free_labels = Vec::new();
        let mut inner_fractions = Vec::new();
        for bx in boxes {
            let BoxTerm {
                label,
                bound,
                weights: w,
                ..
            } = bx;
            if w.iter().all(Zero::is_zero) {
                continue;
            }
            match bound {
                None => {
                    free_labels.push(label);
                    free.push(w);
                }
                Some(b) if b.is_zero() => {}
                Some(b) => {
                    let inner = bx.inner_fraction;
                    // A vertex witness for a strict bound must lie inside the box.
                    inner_fractions.push(if bx.strict {
                        &inner - &inner / (BigInt::one() << 64)
                    } else {
                        inner
                    });
                    active.push((label, b, w));
                }
            }
        }
        if active.len() > MAX_BOX_DIMENSIONS {
            return Err(too_many_boxes(active.len(), MAX_BOX_DIMENSIONS));
        }
        if !free_labels.is_empty() {
            return self.profiled(ctx, cov.upper(), &r, &free, &active, free_labels);
        }

        let (chi2, systematics) = if active.is_empty() {
            let q = f.quad(&r);
            let q = lower.as_ref().map_or_else(
                || q.clone(),
                |l| Real::from_interval(Interval::new(l.quad(&r).lo(), q.hi())),
            );
            self.put("chi2", &q);
            (q, None)
        } else {
            let inner =
                (!inner_fractions.iter().all(One::is_one)).then_some(inner_fractions.as_slice());
            let upper = box_chi2(&f, &r, &active, inner)?;
            let mut lo = upper.min.lo;
            let mut attained_hi = upper.max.lo;
            if let Some(l) = &lower {
                let lower = box_chi2(l, &r, &active, inner)?;
                lo = lower.min.lo;
                attained_hi = lower.max.lo;
            }
            let hi = upper.max.hi;
            self.put_interval("chi2", &lo, &hi);
            // Continuity on the connected box attains every score from min.hi to max.lo.
            let systematics = (upper.min.hi < attained_hi).then(|| {
                let labels = active.iter().map(|(l, _, _)| l.clone()).collect();
                (labels, Interval::new(upper.min.hi, attained_hi))
            });
            (Real::from_interval(Interval::new(lo, hi)), systematics)
        };

        let pull = match &single {
            Some((_, res, var)) if active.is_empty() => var.pow_rat(1, 2).and_then(|s| res.div(&s)),
            _ => chi2.pow_rat(1, 2),
        };
        let mut locals = Env::from([("chi2".to_string(), V::new(chi2.clone()))]);
        if let Some(p) = pull {
            locals.insert("pull".to_string(), V::new(p));
        }
        let cov_sha = runs.iter().find_map(|r| match &r.noise {
            Noise::Cov(_, sha) => Some(sha.clone()),
            _ => None,
        });
        let record = self.record(runs, model, "chi2", real_value(&chi2), "1", cov_sha);
        self.gaussian_verdict(ctx, &locals, total, systematics, record)
    }

    /// Profiles unbounded shifts `U` out exactly, `chi2 = (T r)^T (T V T^T)^-1 (T r)` for rows `T` spanning
    /// the complement of `U`, minimised over the finite boxes. A residual the shifts cannot absorb that
    /// already exceeds a declared chi2 budget is a conflict; otherwise the shifts leave it non-identifiable.
    fn profiled(
        &mut self,
        ctx: &Ctx<'_>,
        cov: &[Vec<Q>],
        r: &[Real],
        free: &[Vec<Q>],
        active: &[(String, Q, Vec<Q>)],
        labels: Vec<String>,
    ) -> Run<Outcome> {
        // Profiling can decide a verdict without evaluating every accept clause.
        if self.p.has_def_guards() {
            consistency::scan_accept_guards(ctx, self.cmp, &self.accepts())?;
        }
        let label = labels.join("`, `");
        let degenerate = Outcome::NonIdentifiable {
            method: EvidenceMethod::StatisticalComparison,
            direction: plumb_domain::Degeneracy::UnboundedSystematics(labels),
            degeneracy_witness: format!(
                "Unbounded shifts along nonzero responses (`{label}`) absorb residuals in those directions"
            ),
        };
        let t = left_null_basis(free, r.len());
        if t.is_empty() {
            return Ok(degenerate);
        }
        let (l, d) = ldlt_factor(&congruence(&t, cov)).ok_or_else(|| {
            Halt::Failed("the profiled covariance lost positive definiteness".to_string())
        })?;
        let f = Ldlt::new(l, d);
        let rt: Vec<Real> = t
            .iter()
            .map(|row| {
                row.iter()
                    .zip(r)
                    .filter(|(w, _)| !w.is_zero())
                    .fold(Real::int(0), |acc, (w, x)| acc.add(&x.scale(w)))
            })
            .collect();
        let boxes: Vec<(String, Q, Vec<Q>)> = active
            .iter()
            .map(|(label, b, w)| {
                let wt = t.iter().map(|row| dot(row, w)).collect();
                (label.clone(), b.clone(), wt)
            })
            .collect();
        let lo = if boxes.is_empty() {
            f.quad(&rt).lo()
        } else {
            box_chi2(&f, &rt, &boxes, None)?.min.lo
        };
        self.measures
            .insert("chi2_profiled.lo".into(), report(&lo, false).into());
        if self.budget_rejects(ctx, &lo, r.len())? {
            return Ok(Outcome::Conflict {
                kind: ConflictKind::DeclaredBudgetExceeded,
                method: EvidenceMethod::StatisticalComparison,
                witness: format!(
                    "chi2 >= {} for every value of the unbounded `{label}`, outside the declared acceptance budget",
                    report(&lo, false)
                ),
            });
        }
        Ok(degenerate)
    }

    /// Whether a joint chi2 cut fails for every chi2 of at least `lower`.
    fn budget_rejects(&mut self, ctx: &Ctx<'_>, lower: &Q, dof: usize) -> Run<bool> {
        if self.cutoff(dof)?.is_some_and(|cut| *lower > cut.hi) {
            return Ok(true);
        }
        let one = UnitScale::one();
        let ev = Ev::root(ctx, None, &one);
        let env = Env::new().with_unavailable_statistics(self.cmp);
        let is_chi2 = |e: &Expr| matches!(&e.kind, ExprKind::Name(p) if p.dotted() == "chi2");
        let mut rejects = false;
        for accept in self.accepts() {
            let ExprKind::Chain { first, links } = &accept.kind else {
                continue;
            };
            let [(op, rhs)] = links.as_slice() else {
                continue;
            };
            let (strict, bound_expr) = match op {
                CmpOp::Le if is_chi2(first) => (false, rhs),
                CmpOp::Lt if is_chi2(first) => (true, rhs),
                CmpOp::Ge if is_chi2(rhs) => (false, first.as_ref()),
                CmpOp::Gt if is_chi2(rhs) => (true, first.as_ref()),
                _ => continue,
            };
            let budget = match ev.real(bound_expr, &env) {
                Ok(budget) => budget,
                Err(err @ EvalError::DefGuard(_)) => return Err(err.into()),
                Err(err @ (EvalError::Domain(_) | EvalError::Unresolved(_))) => {
                    return Err(err.into());
                }
                Err(_) => continue,
            };
            let hi = budget.hi();
            rejects |= *lower > hi || (strict && *lower == hi);
        }
        Ok(rejects)
    }

    pub(super) fn put_interval(&mut self, key: &str, lo: &Q, hi: &Q) {
        self.measures
            .insert(key.to_owned(), reported_interval(lo, hi).into());
    }

    pub(super) fn bound(
        &mut self,
        ctx: &Ctx<'_>,
        runs: &[ObsRun],
        model: &Model<'a>,
    ) -> Run<Outcome> {
        let Model::Bound { cond, args } = model else {
            return failed(format!(
                "`{}` compares against a condition bound",
                self.method()
            ));
        };
        let [run] = runs else {
            return failed("bound comparisons take one observation");
        };
        let [i] = run.selected.as_slice() else {
            return failed("bound comparisons take one scalar observation");
        };
        if let Some(bx) = run.active_box() {
            return Err(Halt::Blocked(
                RefusalReason::UnconsumedBias,
                Some(bx.label.clone()),
                format!(
                    "`{}` has no term for the bounded systematic `{}`",
                    self.method(),
                    bx.label
                ),
            ));
        }
        if run
            .shared
            .iter()
            .any(|(_, col)| col.iter().any(|w| !w.is_zero()))
        {
            return Err(Halt::Blocked(
                RefusalReason::UnconsumedBias,
                Some(format!("{}.shared", run.name)),
                format!(
                    "`{}` has no term for the shared nuisance on `{}`",
                    self.method(),
                    run.name
                ),
            ));
        }
        self.gate_validity(ctx, run, None)?;
        require_uncertainty(&run.unspecified_uncertainty)?;
        let s_si = run.vals[*i].scale_unit(&run.scale);
        let Some((first, rest)) = cond.params.split_first() else {
            return failed(format!("condition `{}` has no parameters", cond.name));
        };
        let one = UnitScale::one();
        let ev = Ev::root(ctx, None, &one);
        let names: Vec<String> = rest.iter().map(|p| p.name.text.clone()).collect();
        let env: Env<V> = ev.bind_positional(&names, args, &Env::new())?;
        let Prop::Holds(body) = &cond.body else {
            return failed(format!("condition `{}` is not a closed bound", cond.name));
        };
        let ExprKind::Chain { first: lhs, links } = &body.kind else {
            return failed(format!("condition `{}` is not an inequality", cond.name));
        };
        let [(op, rhs)] = links.as_slice() else {
            return failed(format!(
                "condition `{}` is not a single inequality",
                cond.name
            ));
        };
        let upper = match op {
            CmpOp::Le | CmpOp::Lt => true,
            CmpOp::Ge | CmpOp::Gt => false,
            _ => return failed(format!("condition `{}` is not an inequality", cond.name)),
        };
        let param = &first.name.text;
        let is_param = |e: &Expr| matches!(&e.kind, ExprKind::Name(p) if !p.declaration && p.dotted() == *param);
        let magnitude = |e: &Expr| {
            matches!(&e.kind, ExprKind::Call { callee, args }
                if callee.builtin_ref() == Some("abs") && args.len() == 1 && is_param(&args[0].value))
        };
        let independent = |e: &Expr| {
            let mut uses_param = false;
            free_names(e, &mut Vec::new(), &mut |p, _| {
                uses_param |= p.dotted() == *param
            });
            !uses_param
        };
        let mut direct = None;
        for (operand, limit, upper) in [(lhs.as_ref(), rhs, upper), (rhs, lhs.as_ref(), !upper)] {
            if (is_param(operand) || magnitude(operand)) && independent(limit) {
                let limit = ev.real(limit, &env)?;
                let value = if magnitude(operand) {
                    s_si.abs()
                } else {
                    s_si.clone()
                };
                direct = Some((value, limit, upper));
                break;
            }
        }
        let (value, limit, upper) = match direct {
            Some(bound) => bound,
            None => {
                let unsupported = || {
                    Halt::Blocked(
                        RefusalReason::IncompatibleConditioning,
                        Some(cond.name.clone()),
                        "the condition needs a certified scalar threshold in observation units"
                            .into(),
                    )
                };
                let mut symbolic = env
                    .map(|v| MPoly::lift(v.scalar()?))
                    .ok_or_else(unsupported)?;
                symbolic.insert(param.clone(), MPoly::var_pi(0, run.scale.pi_pow));
                let eval = |expr| {
                    ev.eval(expr, &symbolic).map_err(|err| {
                        if matches!(
                            &err,
                            EvalError::DefGuard(DefGuardFailure {
                                violated: false,
                                ..
                            })
                        ) {
                            let mut at_observation = env.clone();
                            at_observation.insert(param.clone(), V::new(s_si.clone()));
                            if let Err(
                                at_point @ EvalError::DefGuard(DefGuardFailure {
                                    violated: true,
                                    ..
                                }),
                            ) = ev.real(expr, &at_observation)
                            {
                                return at_point.into();
                            }
                        }
                        err.halt_with(|_| unsupported())
                    })
                };
                let a = eval(lhs)?;
                let b = eval(rhs)?;
                let (offset, slopes) = a
                    .sub(&b)
                    .and_then(|p| p.affine_terms(&[0]))
                    .ok_or_else(unsupported)?;
                let slope = &slopes[0];
                if slope.is_zero() {
                    return Err(unsupported());
                }
                let limit = Real::tracked(-offset / slope, run.scale.pi_pow);
                (s_si, limit, upper == slope.is_positive())
            }
        };
        let gap = if upper {
            value.sub(&limit)
        } else {
            limit.sub(&value)
        };
        let bound = limit
            .unscale_unit(&run.scale)
            .ok_or_else(|| Halt::Failed("unit scale is zero".into()))?;
        if self.method() == "postselected_bound" {
            self.gate_postselection(ctx, run, upper, &bound)?;
        }
        self.put("bound", &bound);
        let prediction = format!("condition:{}", cond.name);
        if self.method() == "published_null_test" {
            let Noise::Null { p_value } = &run.noise else {
                return failed(format!("`{}` has no published null test", run.name));
            };
            self.put("p_value", p_value);
            let record =
                self.record_with(runs, &prediction, "p_value", real_value(p_value), "1", None);
            return match cmp3(CmpOp::Gt, &gap, &Real::int(0)) {
                Some(true) => {
                    let locals = Env::from([("p_value".to_string(), V::new(p_value.clone()))]);
                    self.verdict(ctx, locals, "p_value", p_value, None, record)
                }
                Some(false) => Ok(Outcome::Compared { record }),
                None => Ok(Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    detail: format!(
                        "`{}` is not resolved against the tested bound {}",
                        run.name,
                        real_value(&bound)
                    ),
                }),
            };
        }
        let Noise::Sigma(sig) = &run.noise else {
            return failed(format!("`{}` has no Gaussian sigma", run.name));
        };
        let sigma = sig
            .get(*i)
            .ok_or_else(|| Halt::Failed(format!("`{}` has no sigma for its row", run.name)))?;
        if cmp3(CmpOp::Gt, sigma, &Real::int(0)) != Some(true) {
            return Err(Halt::Blocked(
                RefusalReason::NonPositiveDefiniteCovariance,
                None,
                format!("`{}` has a non-positive Gaussian sigma", run.name),
            ));
        }
        let sigma_si = sigma.scale_unit(&run.scale);
        let excess = gap
            .div(&sigma_si)
            .ok_or_else(|| Halt::Failed("zero sigma".to_string()))?;
        self.put("excess", &excess);
        let locals = Env::from([("excess".to_string(), V::new(excess.clone()))]);
        let record = self.record_with(runs, &prediction, "excess", real_value(&excess), "1", None);
        self.verdict(ctx, locals, "excess", &excess, None, record)
    }

    /// Larsson: coincidence-conditioned correlations at efficiency `eta` admit local models up to
    /// `min(4, 4 / eta - 2)`, so the compared bound must be at least that large.
    fn gate_postselection(
        &self,
        ctx: &Ctx<'_>,
        run: &ObsRun,
        upper: bool,
        bound: &Real,
    ) -> Run<()> {
        let label = format!("{}.select", run.name);
        let refuse = |reason: RefusalReason, detail: String| {
            Err(Halt::Blocked(reason, Some(label.clone()), detail))
        };
        for (mode, predicate) in &run.pending {
            if *mode != SelectMode::TruncateLatent {
                continue;
            }
            let eta = match &predicate.kind {
                ExprKind::Call { callee, args } if callee.builtin_ref() == Some("coincidence") => {
                    named_arg(args, "efficiency")
                }
                _ => None,
            };
            let Some(eta) = eta else {
                return refuse(
                    RefusalReason::UnconsumedBias,
                    format!(
                        "the latent selection on `{}` is not a coincidence efficiency",
                        run.name
                    ),
                );
            };
            if !upper {
                return refuse(
                    RefusalReason::UnconsumedBias,
                    "Larsson's bound only relaxes an upper bound".to_string(),
                );
            }
            let one = UnitScale::one();
            let eta = Ev::root(ctx, None, &one).real(eta, &Env::new())?;
            let zero = Real::int(0);
            if cmp3(CmpOp::Gt, &eta, &zero) != Some(true)
                || cmp3(CmpOp::Le, &eta, &Real::int(1)) != Some(true)
            {
                return refuse(
                    RefusalReason::DomainViolation,
                    format!(
                        "coincidence efficiency {} is not in (0, 1]",
                        real_value(&eta)
                    ),
                );
            }
            let larsson = Real::int(4)
                .div(&eta)
                .map(|x| x.sub(&Real::int(2)).min(&Real::int(4)))
                .ok_or_else(|| Halt::Failed("zero efficiency".to_string()))?;
            if cmp3(CmpOp::Ge, bound, &larsson) != Some(true) {
                return refuse(
                    RefusalReason::UnconsumedBias,
                    format!(
                        "the compared bound {} is below Larsson's postselected local bound {} at efficiency {}",
                        real_value(bound),
                        real_value(&larsson),
                        real_value(&eta)
                    ),
                );
            }
        }
        Ok(())
    }

    pub(super) fn verdict(
        &self,
        ctx: &Ctx<'_>,
        locals: Env<V>,
        metric: &str,
        value: &Real,
        systematics: Option<(Vec<String>, Interval)>,
        record: ComparisonRecord,
    ) -> Run<Outcome> {
        self.verdict_with(ctx, &locals, metric, systematics, record, None, value)
    }

    pub(super) fn gaussian_verdict(
        &mut self,
        ctx: &Ctx<'_>,
        locals: &Env<V>,
        dof: usize,
        systematics: Option<(Vec<String>, Interval)>,
        record: ComparisonRecord,
    ) -> Run<Outcome> {
        let cutoff = self.cutoff(dof)?.map(Real::from_interval);
        let chi2 = locals
            .get("chi2")
            .and_then(V::scalar)
            .expect("Gaussian verdict needs scalar chi2");
        self.verdict_with(
            ctx,
            locals,
            "chi2",
            systematics,
            record,
            cutoff.as_ref(),
            chi2,
        )
    }

    fn cutoff(&mut self, dof: usize) -> Run<Option<Interval>> {
        self.cmp
            .scope_alpha
            .as_ref()
            .map(|a| chi_square::read_cutoff(&mut self.measures, "chi2", a, dof))
            .transpose()
    }

    #[allow(clippy::too_many_arguments)]
    fn verdict_with(
        &self,
        ctx: &Ctx<'_>,
        locals: &Env<V>,
        metric: &str,
        systematics: Option<(Vec<String>, Interval)>,
        record: ComparisonRecord,
        cutoff: Option<&Real>,
        value: &Real,
    ) -> Run<Outcome> {
        let accepts = self.accepts();
        if accepts.is_empty() && cutoff.is_none() {
            return Ok(Outcome::Compared { record });
        }
        let one = UnitScale::one();
        let ev = Ev::root(ctx, None, &one);
        let is_fit = self.p.fits.contains_key(&self.cmp.name);
        let accepts_at = |env: Env<V>| -> Run<Option<bool>> {
            // Fits have their own acceptance bindings and track other names as dependencies.
            let env = if is_fit {
                env
            } else {
                env.with_unavailable_statistics(self.cmp)
            };
            let mut truth = cutoff.map_or(Some(true), |cut| {
                cmp3(
                    CmpOp::Le,
                    env.get("chi2")
                        .and_then(V::scalar)
                        .expect("calibrated cut needs scalar chi2"),
                    cut,
                )
            });
            for accept in &accepts {
                truth = and3(truth, ev.truth(accept, &env)?);
            }
            Ok(truth)
        };
        let text = real_value(value);
        Ok(match accepts_at(locals.clone())? {
            Some(true) => Outcome::Compared { record },
            Some(false) => Outcome::Conflict {
                kind: ConflictKind::DeclaredBudgetExceeded,
                method: EvidenceMethod::StatisticalComparison,
                witness: format!("{metric} = {text} lies outside the declared acceptance budget"),
            },
            None => {
                if let Some((limited_by, attained)) = systematics {
                    let at_score = |score| {
                        let chi2 = Real::Exact(score);
                        let mut env = Env::from([("chi2".into(), V::new(chi2.clone()))]);
                        if let Some(pull) = chi2.pow_rat(1, 2) {
                            env.insert("pull".into(), V::new(pull));
                        }
                        accepts_at(env)
                    };
                    if let (Some(a), Some(b)) = (at_score(attained.lo)?, at_score(attained.hi)?)
                        && a != b
                    {
                        return Ok(Outcome::SystematicsLimited {
                            evidence: plumb_domain::SystematicsEvidence::CutoffCrossing,
                            limited_by,
                            enclosure: Some(reported_interval(&value.lo(), &value.hi())),
                            detail: metric.to_owned(),
                        });
                    }
                }
                Outcome::Unresolved {
                    reason: UnresolvedReason::BoundTooLoose,
                    detail: format!(
                        "{metric} enclosure {text} does not resolve the acceptance budget"
                    ),
                }
            }
        })
    }

    pub(super) fn record(
        &self,
        runs: &[ObsRun],
        model: &Model<'a>,
        metric: &str,
        value: Measure,
        unit: &str,
        cov: Option<String>,
    ) -> ComparisonRecord {
        let prediction = match model {
            Model::Observable(o) => self
                .observable_tables(o)
                .into_iter()
                .next()
                .unwrap_or_else(|| format!("observable:{}", o.name)),
            Model::Plan(plan) => format!("bridge:{}", plan.id()),
            Model::Bound { cond, .. } => format!("condition:{}", cond.name),
        };
        self.record_with(runs, &prediction, metric, value, unit, cov)
    }

    fn observable_tables(&self, obs: &ResolvedObservable) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        for s in &obs.stages {
            if let Stage::Value(e) = &s.node {
                visit_names(e, &mut |p| {
                    if let Some(LoadedArtifact::Table(_, source)) =
                        self.prog.artifacts.get(&p.dotted())
                    {
                        out.insert(source.dataset_sha256().into_owned());
                    }
                });
            }
        }
        out
    }

    pub(super) fn record_with(
        &self,
        runs: &[ObsRun],
        prediction: &str,
        metric: &str,
        value: Measure,
        unit: &str,
        cov: Option<String>,
    ) -> ComparisonRecord {
        let join = |f: &dyn Fn(&ObsRun) -> String| runs.iter().map(f).collect::<Vec<_>>().join(";");
        let conditioning = join(&|r| {
            if r.conditioning.is_empty() {
                "unconditioned".to_string()
            } else {
                r.conditioning.join(";")
            }
        });
        let mut precision_identities = runs
            .iter()
            .filter_map(|run| match &run.noise {
                Noise::Precision(p, sha) => Some(p.receipt_identity(sha, &run.unit, &run.selected)),
                _ => None,
            })
            .peekable();
        let covariance_sha256 = if precision_identities.peek().is_some() {
            Some(
                cov.into_iter()
                    .filter(|id| !id.is_empty())
                    .chain(precision_identities)
                    .collect::<Vec<_>>()
                    .join(";"),
            )
        } else {
            cov
        };
        ComparisonRecord {
            metric: metric.to_string(),
            conditioning,
            observation_sha256: join(&|r| {
                r.value_sha
                    .clone()
                    .unwrap_or_else(|| format!("inline:{}", r.name))
            }),
            prediction_sha256: prediction.to_string(),
            covariance_sha256,
            axis_sha256: join(&|r| r.axis_sha.clone().unwrap_or_default()),
            value,
            unit: unit.to_string(),
        }
    }
}
/// A basis of the length-`m` row vectors orthogonal to every column in `columns`, by exact elimination,
/// so linearly dependent columns cost nothing.
pub(super) fn left_null_basis(columns: &[Vec<Q>], m: usize) -> Vec<Vec<Q>> {
    let mut a: Vec<Vec<Q>> = columns.to_vec();
    let mut pivots: Vec<usize> = Vec::new();
    for c in 0..m {
        let r = pivots.len();
        let Some(found) = (r..a.len()).find(|&i| !a[i][c].is_zero()) else {
            continue;
        };
        a.swap(r, found);
        let inv = a[r][c].recip();
        for x in &mut a[r] {
            *x *= &inv;
        }
        let pivot = a[r].clone();
        for (i, row) in a.iter_mut().enumerate() {
            if i != r && !row[c].is_zero() {
                let f = row[c].clone();
                for (x, p) in row.iter_mut().zip(&pivot) {
                    *x -= &f * p;
                }
            }
        }
        pivots.push(c);
        if pivots.len() == a.len() {
            break;
        }
    }
    (0..m)
        .filter(|c| !pivots.contains(c))
        .map(|free| {
            let mut t = vec![q_zero(); m];
            t[free] = q_one();
            for (row, &pc) in pivots.iter().enumerate() {
                t[pc] = -a[row][free].clone();
            }
            t
        })
        .collect()
}

pub(super) fn dot(a: &[Q], b: &[Q]) -> Q {
    a.iter()
        .zip(b)
        .filter(|(x, y)| !x.is_zero() && !y.is_zero())
        .map(|(x, y)| x * y)
        .sum()
}

/// `T V T^T`.
pub(super) fn congruence(t: &[Vec<Q>], v: &[Vec<Q>]) -> Vec<Vec<Q>> {
    let tv: Vec<Vec<Q>> = t
        .iter()
        .map(|row| {
            let mut projected = vec![q_zero(); v.len()];
            for (q, cov_row) in row.iter().zip(v).filter(|(q, _)| !q.is_zero()) {
                for (s, c) in projected.iter_mut().zip(cov_row) {
                    if !c.is_zero() {
                        *s += q * c;
                    }
                }
            }
            projected
        })
        .collect();
    tv.iter()
        .map(|a| t.iter().map(|b| dot(a, b)).collect())
        .collect()
}

#[derive(Clone)]
pub(super) struct Ldlt {
    pub(super) l: Vec<Vec<Q>>,
    pub(super) d: Vec<Q>,
    bareiss: Vec<crate::num::BareissForward>,
    /// The columns of the nonzero entries left of each diagonal, in ascending order.
    below: Vec<Vec<usize>>,
}

pub(super) struct WhitenedGram {
    columns: Vec<Vec<Real>>,
    gram: Vec<Vec<Interval>>,
    bits: u32,
}

impl Ldlt {
    pub(super) fn new(l: Vec<Vec<Q>>, d: Vec<Q>) -> Self {
        Self::with_forward(l, d, Vec::new())
    }

    pub(super) fn factor(cov: &[Vec<Q>]) -> Option<Self> {
        let ((l, d), bareiss) = crate::num::ldlt_factor_with_forward(cov)?;
        Some(Self::with_forward(l, d, bareiss))
    }

    fn with_forward(l: Vec<Vec<Q>>, d: Vec<Q>, bareiss: Vec<crate::num::BareissForward>) -> Self {
        let below = l
            .iter()
            .enumerate()
            .map(|(i, row)| (0..i).filter(|&j| !row[j].is_zero()).collect())
            .collect();
        Self {
            l,
            d,
            bareiss,
            below,
        }
    }

    pub(super) fn decoupled_subset(&self, rows: &[usize]) -> Self {
        let l = rows
            .iter()
            .map(|&i| rows.iter().map(|&j| self.l[i][j].clone()).collect())
            .collect();
        let d = rows.iter().map(|&i| self.d[i].clone()).collect();
        let bareiss = self
            .bareiss
            .iter()
            .filter_map(|c| c.restrict(rows))
            .collect();
        Self::with_forward(l, d, bareiss)
    }

    fn forward(&self, v: &[Real]) -> Vec<Real> {
        let mut exact = if self.bareiss.is_empty() {
            Vec::new()
        } else {
            vec![None; v.len()]
        };
        for component in &self.bareiss {
            let rhs = component
                .rows
                .iter()
                .map(|&i| v[i].exact())
                .collect::<Option<Vec<_>>>();
            if let Some(solved) = rhs.and_then(|rhs| component.solve(&rhs)) {
                for (&i, value) in component.rows.iter().zip(solved) {
                    exact[i] = Some(value);
                }
            }
        }
        let mut y: Vec<Real> = Vec::with_capacity(v.len());
        for (i, vi) in v.iter().enumerate() {
            if let Some(value) = exact.get_mut(i).and_then(Option::take) {
                y.push(Real::Exact(value));
                continue;
            }
            let mut s = vi.clone();
            for &j in &self.below[i] {
                s = s.sub(&y[j].scale(&self.l[i][j]));
            }
            y.push(s);
        }
        y
    }

    pub(super) fn quad(&self, v: &[Real]) -> Real {
        let y = self.forward(v);
        y.iter().zip(&self.d).fold(Real::int(0), |acc, (yi, di)| {
            acc.add(&yi.sq().unscale(di).expect("positive pivot"))
        })
    }

    pub(super) fn bilin(&self, u: &[Real], v: &[Real]) -> Real {
        self.whitened_bilin(&self.forward(u), &self.forward(v))
    }

    fn whitened_bilin(&self, u: &[Real], v: &[Real]) -> Real {
        u.iter()
            .zip(v)
            .zip(&self.d)
            .fold(Real::int(0), |acc, ((a, b), di)| {
                acc.add(&a.mul(b).unscale(di).expect("positive pivot"))
            })
    }

    pub(super) fn gram(&self, columns: &[Vec<Real>]) -> Vec<Vec<Interval>> {
        self.whiten_gram(columns).gram
    }

    pub(super) fn whiten_gram(&self, columns: &[Vec<Real>]) -> WhitenedGram {
        let whitened: Vec<_> = columns.iter().map(|column| self.forward(column)).collect();
        let mut gram = vec![vec![Interval::zero(); whitened.len()]; whitened.len()];
        for (i, a) in whitened.iter().enumerate() {
            for (j, b) in whitened[..=i].iter().enumerate() {
                let entry = self.whitened_bilin(a, b).iv();
                gram[j][i] = entry.clone();
                gram[i][j] = entry;
            }
        }
        WhitenedGram {
            columns: whitened,
            gram,
            bits: interval_bits(),
        }
    }

    /// `whiten_gram(columns)` for `columns` that insert `inserted` into the columns of `base`:
    /// the base's whitened columns and their Gram entries carry over unchanged.
    pub(super) fn whiten_extended_gram(
        &self,
        base: &WhitenedGram,
        columns: &[Vec<Real>],
        inserted: &Range<usize>,
    ) -> WhitenedGram {
        if base.bits != interval_bits()
            || inserted.start > base.columns.len()
            || base.columns.len() + inserted.len() != columns.len()
        {
            return self.whiten_gram(columns);
        }
        let carried = |k: usize| match k {
            k if k < inserted.start => Some(k),
            k if inserted.contains(&k) => None,
            k => Some(k - inserted.len()),
        };
        let whitened: Vec<_> = columns
            .iter()
            .enumerate()
            .map(|(k, column)| match carried(k) {
                Some(old) => base.columns[old].clone(),
                None => self.forward(column),
            })
            .collect();
        let mut gram = vec![vec![Interval::zero(); whitened.len()]; whitened.len()];
        for (i, a) in whitened.iter().enumerate() {
            for (j, b) in whitened[..=i].iter().enumerate() {
                let entry = match (carried(i), carried(j)) {
                    (Some(i), Some(j)) => base.gram[i][j].clone(),
                    _ => self.whitened_bilin(a, b).iv(),
                };
                gram[j][i] = entry.clone();
                gram[i][j] = entry;
            }
        }
        WhitenedGram {
            columns: whitened,
            gram,
            bits: base.bits,
        }
    }

    pub(super) fn residual_gram(
        &self,
        residual: &[Real],
        fixed: &WhitenedGram,
    ) -> Vec<Vec<Interval>> {
        let residual = self.forward(residual);
        let mut first = vec![self.whitened_bilin(&residual, &residual).iv()];
        first.extend(
            fixed
                .columns
                .iter()
                .map(|col| self.whitened_bilin(&residual, col).iv()),
        );
        std::iter::once(first.clone())
            .chain(
                first
                    .into_iter()
                    .skip(1)
                    .zip(&fixed.gram)
                    .map(|(entry, row)| {
                        std::iter::once(entry).chain(row.iter().cloned()).collect()
                    }),
            )
            .collect()
    }
}

/// In normalized coordinates each bounded shift is a column of the Gaussian Gram matrix.
fn box_chi2(
    f: &Ldlt,
    r: &[Real],
    boxes: &[(String, Q, Vec<Q>)],
    inner: Option<&[Q]>,
) -> Run<validated::BoxExtrema> {
    let mut columns = vec![r.to_vec()];
    columns.extend(
        boxes
            .iter()
            .map(|(_, b, w)| w.iter().map(|v| Real::Exact(b * v)).collect()),
    );
    let mut gram = vec![vec![Interval::from_int(0); columns.len()]; columns.len()];
    for (i, a) in columns.iter().enumerate() {
        gram[i][i] = f.quad(a).iv();
        for (j, b) in columns[..i].iter().enumerate() {
            let entry = f.bilin(a, b).iv();
            gram[j][i] = entry.clone();
            gram[i][j] = entry;
        }
    }
    validated::box_extrema(&gram, inner)
}
