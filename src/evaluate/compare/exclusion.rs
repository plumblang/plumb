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

impl<'a> Kernel<'a> {
    pub(super) fn exclusion(
        &mut self,
        ctx: &Ctx<'_>,
        runs: &[ObsRun],
        model: &Model<'a>,
    ) -> Run<Outcome> {
        let [run] = runs else {
            return failed("exclusion contours take one observation");
        };
        let [i] = run.selected.as_slice() else {
            return failed("exclusion contours take one scalar limit");
        };
        let Noise::Limit { confidence } = &run.noise else {
            return Err(Halt::Blocked(
                RefusalReason::IncompatibleConditioning,
                Some(run.name.clone()),
                "exclusion_contour requires an observation with a published upper confidence limit"
                    .into(),
            ));
        };
        self.put("confidence", confidence);
        let prediction = self.predictions(ctx, run, model)?;
        gate_gaussian_shifts(&prediction.shared, *i)?;
        let center = &prediction.vals[0];
        let predicted = widen(center, &shifts(*i, &prediction.boxes, &[])?.outer);
        let limit = observable_range(run, *i)?;
        self.gate_validity(ctx, run, Some(std::slice::from_ref(&predicted)))?;

        require_uncertainty(&run.unspecified_uncertainty)?;
        require_uncertainty(&prediction.unspecified_uncertainty)?;
        let residual = center.sub(&run.vals[*i]);
        let shift = shifts(*i, &prediction.boxes, &run.boxes)?;
        let excess = widen(&residual, &shift.outer);
        self.put("predicted", &predicted);
        self.put("limit", &limit);
        self.put("excess", &excess);
        let detail = format!(
            "prediction minus published upper limit is {} {} at confidence {}",
            real_text(&excess),
            run.unit,
            real_text(confidence)
        );
        let inner_lo = residual.hi() - &shift.inner;
        let pass_exists = inner_lo.is_negative() || (inner_lo.is_zero() && !shift.open);
        let conflict_exists = residual.lo() + &shift.inner > q_zero();
        Ok(if excess.hi() <= q_zero() {
            let mut record = self.record(
                runs,
                model,
                "predicted",
                real_text(&predicted),
                &run.unit,
                None,
            );
            record.conditioning.push_str(&format!(
                ";published_limit(confidence={})",
                real_text(confidence)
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
                limited_by: shift.labels,
                enclosure: detail,
            }
        } else {
            Outcome::Unresolved {
                reason: UnresolvedReason::BoundTooLoose,
                detail,
            }
        })
    }
}
