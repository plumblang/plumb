use super::*;

struct Shifts {
    outer: Q,
    inner: Q,
    labels: Vec<String>,
    open: bool,
}

/// Both operands' box widths are in observation units. Each canonical shift takes
/// one value in prediction minus limit, even when the operands use different units.
fn shifts(row: usize, prediction: &[BoxTerm], limit: &[BoxTerm]) -> Run<Shifts> {
    let mut terms = BTreeMap::new();
    for (boxes, sign) in [(prediction, 1), (limit, -1)] {
        for bx in boxes {
            let entry = terms
                .entry(&bx.key)
                .or_insert((bx, q_zero(), bx.inner_fraction.clone()));
            if entry.0.bound != bx.bound {
                return Err(Halt::Unresolved(format!(
                    "cannot reconcile the half-widths of shared shift `{}`",
                    bx.label
                )));
            }
            entry.1 += q_int(sign) * &bx.weights[row];
            if bx.inner_fraction < entry.2 {
                entry.2.clone_from(&bx.inner_fraction);
            }
        }
    }
    let mut result = Shifts {
        outer: q_zero(),
        inner: q_zero(),
        labels: Vec::new(),
        open: false,
    };
    for (_, (bx, weight, fraction)) in terms {
        if weight.is_zero() {
            continue;
        }
        let Some(bound) = &bx.bound else {
            return Err(Halt::Blocked(
                RefusalReason::UnconsumedBias,
                Some(bx.label.clone()),
                "the published endpoint does not bound this unbounded systematic".into(),
            ));
        };
        let width = bound * weight.abs();
        if !width.is_zero() {
            result.inner += &width * fraction;
            result.outer += width;
            result.open |= bx.strict;
            result.labels.push(bx.label.clone());
        }
    }
    Ok(result)
}

fn widen(center: &Real, radius: &Q) -> Real {
    if radius.is_zero() {
        center.clone()
    } else {
        Real::from_interval(Interval::new(center.lo() - radius, center.hi() + radius))
    }
}

fn gate_gaussian_shifts(shared: &[(String, Vec<Q>)], row: usize) -> Run<()> {
    let mut weights = BTreeMap::new();
    for (key, column) in shared {
        *weights.entry(key).or_insert_with(q_zero) += &column[row];
    }
    if let Some((key, _)) = weights.into_iter().find(|(_, w)| !w.is_zero()) {
        return Err(Halt::Blocked(
            RefusalReason::UnconsumedBias,
            Some(key.clone()),
            "a published upper endpoint supplies no likelihood for an additional Gaussian nuisance"
                .into(),
        ));
    }
    Ok(())
}

pub(super) fn observable_range(run: &ObsRun, row: usize) -> Run<Real> {
    gate_gaussian_shifts(&run.shared, row)?;
    Ok(widen(&run.vals[row], &shifts(row, &run.boxes, &[])?.outer))
}

enum Membership {
    Inside,
    Outside,
    Crosses,
    Unresolved,
}

fn interval_membership(center: &Real, shift: &Shifts, lower: &Q, upper: &Q) -> Membership {
    let lo = center.lo() - &shift.outer;
    let hi = center.hi() + &shift.outer;
    if lo >= *lower && hi <= *upper {
        return Membership::Inside;
    }
    if hi < *lower || lo > *upper || (shift.open && (hi == *lower || lo == *upper)) {
        return Membership::Outside;
    }
    // One attainable shift places the whole numerical centre enclosure inside the published set.
    let from = lower - center.lo();
    let to = upper - center.hi();
    let inside = from <= to
        && if shift.open {
            from < shift.inner && to > -&shift.inner
        } else {
            from <= shift.inner && to >= -&shift.inner
        };
    let outside = center.hi() - &shift.inner < *lower || center.lo() + &shift.inner > *upper;
    if inside && outside {
        Membership::Crosses
    } else {
        Membership::Unresolved
    }
}

impl<'a> Kernel<'a> {
    fn interval_result(
        &mut self,
        run: &ObsRun,
        model: &Model<'a>,
        center: &Real,
        shift: Shifts,
        interval: &PublishedInterval,
    ) -> Outcome {
        let PublishedInterval {
            lower,
            upper,
            level,
            construction,
        } = interval;
        let relative = widen(center, &shift.outer);
        self.put("relative_prediction", &relative);
        self.measures
            .insert("interval".into(), IntervalBound::exact(lower, upper).into());
        self.measures
            .insert("interval.level".into(), q_canonical(level).into());
        let detail = format!(
            "prediction relative to the published interval shifts is {} {} for [{}, {}] at level {}",
            real_value(&relative),
            run.unit,
            q_canonical(lower),
            q_canonical(upper),
            q_canonical(level)
        );
        match interval_membership(center, &shift, lower, upper) {
            Membership::Inside => {
                let mut record = self.record(
                    std::slice::from_ref(run),
                    model,
                    "interval_membership",
                    real_value(&relative),
                    &run.unit,
                );
                record.conditioning.push_str(&format!(
                    ";published_interval(lower={},upper={},level={},assuming={construction})",
                    q_canonical(lower),
                    q_canonical(upper),
                    q_canonical(level)
                ));
                Outcome::Compared { record }
            }
            Membership::Outside => Outcome::Conflict {
                kind: ConflictKind::DeclaredBudgetExceeded,
                method: EvidenceMethod::StatisticalComparison,
                witness: detail,
            },
            Membership::Crosses => Outcome::SystematicsLimited {
                evidence: plumb_domain::SystematicsEvidence::CutoffCrossing,
                limited_by: shift.labels,
                enclosure: Some(reported_interval(&relative.lo(), &relative.hi())),
                detail: format!(
                    "prediction in {} relative to published interval [{}, {}] at level {}",
                    run.unit,
                    q_canonical(lower),
                    q_canonical(upper),
                    q_canonical(level)
                ),
            },
            Membership::Unresolved => Outcome::Unresolved {
                reason: UnresolvedReason::BoundTooLoose,
                detail,
            },
        }
    }

    pub(super) fn exclusion(
        &mut self,
        ctx: &Ctx<'_>,
        runs: &[ObsRun],
        model: &Model<'a>,
    ) -> Run<Outcome> {
        let [run] = runs else {
            return Err(Halt::Blocked(
                RefusalReason::IncompatibleConditioning,
                None,
                "multiple marginal contours supply no joint membership test".into(),
            ));
        };
        let [i] = run.selected.as_slice() else {
            return failed("exclusion contours take one scalar limit");
        };
        match &run.noise {
            Noise::Limit { confidence } => self.put("confidence", confidence),
            Noise::PublishedInterval(_) if !self.accepts().is_empty() => {
                return Err(Halt::Blocked(RefusalReason::IncompatibleConditioning, Some(run.name.clone()), "the published endpoints define the complete test; a separate accept condition cannot be scored".into()));
            }
            Noise::PublishedInterval(_) => {}
            _ => {
                return Err(Halt::Blocked(
                    RefusalReason::IncompatibleConditioning,
                    Some(run.name.clone()),
                    "exclusion_contour requires a published upper limit or scalar interval".into(),
                ));
            }
        }
        let mut prediction = self.predictions(ctx, run, model)?;
        // Check the unsimplified expression first so exact cancellation cannot
        // discharge an undefined branch or bypass an arm's domain guard.
        let affine = if !prediction.vals[0].iv().is_point()
            && self.p.audit_comparisons.contains(&self.cmp.name)
            && let Model::Plan(plan) = model
        {
            consistency::AffineContour::read(ctx, self.cmp, run, *i, plan)
        } else {
            None
        };
        if let Some(form) = &affine
            && let Some(bound) = form.range().intersection(&prediction.vals[0].iv())
        {
            prediction.vals[0] = Real::from_interval(bound);
        }
        gate_gaussian_shifts(&prediction.shared, *i)?;
        let center = &prediction.vals[0];
        gate_gaussian_shifts(&run.shared, *i)?;
        let predicted = match shifts(*i, &prediction.boxes, &[]) {
            Ok(absolute) => Some(widen(center, &absolute.outer)),
            Err(Halt::Blocked(RefusalReason::UnconsumedBias, ..))
                if matches!(run.noise, Noise::PublishedInterval(_))
                    && !Kernel::validity_premises(&self.p.observables[&run.name])
                        .iter()
                        .any(|e| e.reads("predicted")) =>
            {
                None
            }
            Err(halt) => return Err(halt),
        };
        self.gate_validity(ctx, run, predicted.as_ref().map(std::slice::from_ref))?;

        require_uncertainty(&run.unspecified_uncertainty)?;
        require_uncertainty(&prediction.unspecified_uncertainty)?;
        let shift = shifts(*i, &prediction.boxes, &run.boxes)?;
        self.measures
            .insert("contour.unit".into(), run.unit.clone().into());
        if let Some(predicted) = &predicted {
            self.put("predicted", predicted);
        }
        if let Noise::PublishedInterval(interval) = &run.noise {
            if let Some(form) = affine
                && matches!(
                    interval_membership(center, &shift, &interval.lower, &interval.upper),
                    Membership::Unresolved
                )
            {
                form.record_support(
                    self,
                    &Interval::new(
                        &interval.lower - &shift.outer,
                        &interval.upper + &shift.outer,
                    ),
                );
            }
            return Ok(self.interval_result(run, model, center, shift, interval));
        }
        let Noise::Limit { confidence } = &run.noise else {
            unreachable!()
        };
        let predicted = predicted.expect("upper limit checks require an absolute prediction");
        let limit = observable_range(run, *i)?;
        let residual = center.sub(&run.vals[*i]);
        let excess = widen(&residual, &shift.outer);
        self.put("limit", &limit);
        self.put("excess", &excess);
        let detail = format!(
            "prediction minus published upper limit is {} {} at confidence {}",
            real_value(&excess),
            run.unit,
            real_value(confidence)
        );
        let inner_lo = residual.hi() - &shift.inner;
        let pass_exists = inner_lo.is_negative() || (inner_lo.is_zero() && !shift.open);
        let conflict_exists = residual.lo() + &shift.inner > q_zero();
        Ok(if excess.hi() <= q_zero() {
            let mut record =
                self.record(runs, model, "predicted", real_value(&predicted), &run.unit);
            record.conditioning.push_str(&format!(
                ";published_limit(confidence={})",
                real_value(confidence)
            ));
            Outcome::Compared { record }
        } else if excess.lo() > q_zero() || (shift.open && excess.lo().is_zero()) {
            Outcome::Conflict {
                kind: ConflictKind::DeclaredBudgetExceeded,
                method: EvidenceMethod::StatisticalComparison,
                witness: detail,
            }
        } else if pass_exists && conflict_exists {
            Outcome::SystematicsLimited {
                evidence: plumb_domain::SystematicsEvidence::CutoffCrossing,
                limited_by: shift.labels,
                enclosure: Some(reported_interval(&excess.lo(), &excess.hi())),
                detail: format!(
                    "prediction minus published upper limit in {} at confidence {}",
                    run.unit,
                    real_value(confidence)
                ),
            }
        } else {
            Outcome::Unresolved {
                reason: UnresolvedReason::BoundTooLoose,
                detail,
            }
        })
    }
}
