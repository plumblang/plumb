use super::*;

type Cut = (usize, Q);

pub(super) struct Branch<'a> {
    op: CmpOp,
    cuts: Vec<Cut>,
    yes: &'a Expr,
    no: &'a Expr,
}

enum Guard {
    Decided(bool),
    Split(CmpOp, Vec<Cut>),
}

impl Slice {
    pub(super) fn active_branch<'a>(
        &self,
        row: &Row<'_>,
        globals: &Env<MPoly>,
        mut body: &'a Expr,
    ) -> (&'a Expr, Option<Branch<'a>>) {
        while let ExprKind::If { guard, yes, no } = &body.kind {
            match self.guard(row, globals, guard) {
                Some(Guard::Decided(truth)) => body = if truth { yes } else { no },
                Some(Guard::Split(op, cuts)) => return (body, Some(Branch { op, cuts, yes, no })),
                None => {
                    let Some(ordinary) = equal_on_guard(row, globals, guard, yes, no) else {
                        break;
                    };
                    body = ordinary;
                }
            }
        }
        (body, None)
    }

    fn guard(&self, row: &Row<'_>, globals: &Env<MPoly>, guard: &Expr) -> Option<Guard> {
        let (op, diff) = difference(row, globals, guard)?;
        let admitted = |axis: usize, at: &Q| {
            let mut edge = self.outer.clone();
            edge[axis] = Interval::point(at.clone());
            self.admitted(row.ev.cx, row.theory, &self.values(&edge)) != Some(false)
        };
        // A nonzero monomial vanishes on exactly the union of its coordinate zero sets.
        if matches!(op, CmpOp::Eq | CmpOp::Ne) && diff.0.len() == 1 {
            let powers = diff.0.first_key_value()?.0;
            let cuts: Vec<_> = powers
                .iter()
                .map(|&(i, _)| i as usize)
                .filter(|&i| self.outer[i].contains_zero() && admitted(i, &q_zero()))
                .map(|i| (i, q_zero()))
                .collect();
            return Some(if cuts.is_empty() {
                Guard::Decided(op == CmpOp::Ne)
            } else {
                Guard::Split(op, cuts)
            });
        }
        let (constant, terms) = affine(&diff)?;
        let [(axis, slope)] = terms.as_slice() else {
            return diff
                .constant()?
                .iv()
                .compare(op, &Interval::zero())
                .map(Guard::Decided);
        };
        let range = affine_range(&self.outer[*axis], &constant, slope);
        if let Some(truth) = range.compare(op, &Interval::zero()) {
            return Some(Guard::Decided(truth));
        }
        let at = -constant / slope;
        // A strict domain can exclude a boundary retained by its closed enclosure.
        if admitted(*axis, &at)
            || (!matches!(op, CmpOp::Eq | CmpOp::Ne)
                && range.lo.is_negative()
                && range.hi.is_positive())
        {
            return Some(Guard::Split(op, vec![(*axis, at)]));
        }
        Some(Guard::Decided(match op {
            CmpOp::Eq => false,
            CmpOp::Ne => true,
            CmpOp::Le | CmpOp::Lt => range.lo.is_negative(),
            CmpOp::Ge | CmpOp::Gt => range.hi.is_positive(),
        }))
    }

    // Keep an ordinary branch polynomial only if every exceptional face
    // agrees exactly. Collect possible witness coordinates even when it fails.
    pub(super) fn coalesce(
        &self,
        row: &Row<'_>,
        globals: &Env<MPoly>,
        branch: Branch<'_>,
        cuts: &mut Vec<Cut>,
    ) -> Option<MPoly> {
        cuts.extend(branch.cuts.iter().cloned());
        let mut polynomial = |expr| {
            let (body, nested) = self.active_branch(row, globals, expr);
            match nested {
                Some(nested) => self.coalesce(row, globals, nested, cuts),
                None => row.evaluate(globals, body),
            }
        };
        let yes = polynomial(branch.yes);
        let no = polynomial(branch.no);
        let difference = yes.as_ref()?.sub(no.as_ref()?)?;
        if difference.0.is_empty() {
            return yes;
        }
        if !matches!(branch.op, CmpOp::Eq | CmpOp::Ne)
            || !branch
                .cuts
                .iter()
                .all(|(i, at)| vanishes(&difference, *i, at))
        {
            return None;
        }
        if branch.op == CmpOp::Eq { no } else { yes }
    }

    // Bracket an interior root without rounding an irrational coordinate.
    // The full segment must be admissible, including its exceptional point.
    pub(super) fn quadratic_witness(
        &self,
        row: &Row<'_>,
        globals: &Env<MPoly>,
        body: &Expr,
    ) -> Option<usize> {
        let ExprKind::If { guard, yes, no } = &body.kind else {
            return None;
        };
        let (CmpOp::Eq | CmpOp::Ne, diff) = difference(row, globals, guard)? else {
            return None;
        };
        let Quadratic {
            axis,
            center,
            squared,
            ..
        } = quadratic(&diff)?;
        let bounds = &self.inner[axis];
        let right = &bounds.hi - &center;
        let left = &center - &bounds.lo;
        let (near, far, sign) = if right >= left {
            ((-left).max(q_zero()), right, q_one())
        } else {
            ((-right).max(q_zero()), left, -q_one())
        };
        if &near * &near >= squared || &far * &far <= squared {
            return None;
        }
        // For a root distance d, 2*far exceeds both d+near and d+far.
        // Move each endpoint strictly inside, preserving opposite signs.
        let inward = |r: &Q| &center + &sign * (r + (&squared - r * r) / (q_int(2) * &far));
        let (a, b) = (inward(&near), inward(&far));
        let mut segment = self.midpoint();
        segment[axis] = if a < b {
            Interval::new(a, b)
        } else {
            Interval::new(b, a)
        };
        let values = self.admissible(row, &segment)?;
        let image = |expr| Some(row.evaluate(&values, expr)?.into_real().ok()?.iv());
        image(yes)?
            .intersection(&image(no)?)
            .is_none()
            .then_some(axis)
    }

    fn midpoint(&self) -> Vec<Interval> {
        self.inner
            .iter()
            .map(|iv| Interval::point(iv.midpoint()))
            .collect()
    }

    fn admissible(&self, row: &Row<'_>, axes: &[Interval]) -> Option<Env<'static, V>> {
        let values = self.values(axes);
        let contained =
            |value: &Interval, bound: &Interval| value.lo >= bound.lo && value.hi <= bound.hi;
        if !values
            .iter()
            .zip(&self.params.inner)
            .all(|(v, b)| contained(v, b))
        {
            return None;
        }
        match self.admitted(row.ev.cx, row.theory, &values) {
            Some(true) => {}
            // Independent interval arithmetic can lose z = c + k*x*y.
            // Every value here was constructed from that exact relation and
            // the solved affine ties. Check the remaining bounds and exclusions.
            None if self.product.is_some()
                && self.unresolved.is_empty()
                && self
                    .coordinates
                    .iter()
                    .all(|c| contained(&values[c.axis], &self.inner[c.axis]))
                && self
                    .excluded
                    .iter()
                    .all(|(i, x)| x < &values[*i].lo || x > &values[*i].hi) => {}
            _ => return None,
        }
        Some(self.bindings(&values))
    }

    pub(super) fn varies(&self, row: &Row<'_>, axis: usize, cuts: &[Cut]) -> bool {
        let mut point = self.midpoint();
        let cut = cuts.iter().find_map(|(i, at)| (*i == axis).then_some(at));
        if self.varies_at(row, axis, cut, &mut point) {
            return true;
        }
        for (i, at) in cuts {
            if *i == axis {
                continue;
            }
            let saved = std::mem::replace(&mut point[*i], Interval::point(at.clone()));
            let varies = self.varies_at(row, axis, cut, &mut point);
            point[*i] = saved;
            if varies {
                return true;
            }
        }
        false
    }

    // Each fixed background starts a new pair of witnesses.
    fn varies_at(
        &self,
        row: &Row<'_>,
        axis: usize,
        cut: Option<&Q>,
        point: &mut [Interval],
    ) -> bool {
        let mut bounds = self.inner[axis].clone();
        if let Some(p) = &self.product
            && p.inputs.contains(&axis)
        {
            // With the other factor held fixed, the output bound is affine.
            let other = if p.inputs[0] == axis {
                p.inputs[1]
            } else {
                p.inputs[0]
            };
            let slope = &p.scale * &point[other].lo;
            if !slope.is_zero() {
                let relation = Coordinate {
                    axis,
                    offset: p.offset.clone(),
                    slope,
                };
                let Some(clipped) = bounds.intersection(&relation.inverse(&self.inner[p.output]))
                else {
                    return false;
                };
                bounds = clipped;
            }
        }
        let mut previous: Option<Interval> = None;
        let pivot = cut
            .filter(|v| *v >= &bounds.lo && *v <= &bounds.hi)
            .cloned()
            .unwrap_or_else(|| bounds.midpoint());
        for value in [
            pivot.clone(),
            bounds.lo.clone(),
            bounds.hi.clone(),
            (&bounds.lo + &pivot) / q_int(2),
            (&bounds.hi + pivot) / q_int(2),
        ] {
            point[axis] = Interval::point(value);
            if let Some(values) = self.admissible(row, point)
                && let Some(result) = row.enclosure(&values)
            {
                if previous
                    .as_ref()
                    .is_some_and(|a| a.intersection(&result).is_none())
                {
                    return true;
                }
                previous = Some(result);
            }
        }
        false
    }
}

// If the two arms differ by a constant multiple of the guard polynomial,
// the ordinary arm agrees with the other one on every zero of the guard.
fn equal_on_guard<'a>(
    row: &Row<'_>,
    globals: &Env<MPoly>,
    guard: &Expr,
    yes: &'a Expr,
    no: &'a Expr,
) -> Option<&'a Expr> {
    let (op, guard) = difference(row, globals, guard)?;
    let ordinary = match op {
        CmpOp::Eq => no,
        CmpOp::Ne => yes,
        _ => return None,
    };
    let delta = row
        .evaluate(globals, yes)?
        .sub(&row.evaluate(globals, no)?)?;
    if delta.0.is_empty() {
        return Some(ordinary);
    }
    let (key, divisor) = guard.0.first_key_value()?;
    let multiple = delta.0.get(key)?;
    (delta.0.len() == guard.0.len()
        && guard
            .0
            .iter()
            .all(|(m, c)| delta.0.get(m).is_some_and(|v| v * divisor == c * multiple)))
    .then_some(ordinary)
}

fn difference(row: &Row<'_>, globals: &Env<MPoly>, guard: &Expr) -> Option<(CmpOp, MPoly)> {
    let ExprKind::Chain { first, links } = &guard.kind else {
        return None;
    };
    let [(op, right)] = links.as_slice() else {
        return None;
    };
    let diff = row
        .evaluate(globals, first)?
        .sub(&row.evaluate(globals, right)?)?;
    Some((*op, diff))
}

fn vanishes(poly: &MPoly, axis: usize, at: &Q) -> bool {
    if at.is_zero() {
        return poly
            .0
            .keys()
            .all(|m| m.iter().any(|&(i, _)| i as usize == axis));
    }
    let Some((constant, terms)) = affine(poly) else {
        return false;
    };
    matches!(terms.as_slice(), [(i, slope)] if *i == axis && (constant + slope*at).is_zero())
}
