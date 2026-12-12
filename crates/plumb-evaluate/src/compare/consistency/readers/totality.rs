use super::*;
use crate::claims::Function;

impl Slice {
    pub(super) fn defined(
        &self,
        term: &mut Scalar,
        row: &Row<'_>,
        inputs: &SymbolicInputs,
    ) -> bool {
        if !project(term, &inputs.bindings) {
            return false;
        }
        let symbol = |name: &str| format!("@param:{}.{name}", row.theory.name);
        let mut ranges: BTreeMap<_, _> = inputs
            .ranges
            .iter()
            .map(|(n, iv)| (symbol(n), iv.clone()))
            .collect();
        for binder in &row.arm.binders {
            let name = &binder.text;
            if let Some(value) = row
                .row
                .binder_coordinate(row.arm, name)
                .or_else(|| self.params.fixed.get(name))
            {
                ranges.insert(name.clone(), value.iv());
            }
        }
        let mut excluded = BTreeMap::<_, BTreeSet<_>>::new();
        for (i, bound) in &self.excluded {
            // A later equality may have moved the cut onto a different axis.
            let c = &self.coordinates[*i];
            let at = (bound - &c.offset) / &c.slope;
            if at.is_zero() || self.params.pi_pow[c.axis] == 0 {
                excluded
                    .entry(symbol(&self.params.names[c.axis]))
                    .or_default()
                    .insert(at);
            }
        }
        Domain {
            ranges,
            excluded,
            ev: row.ev,
        }
        .covers(term)
    }
}

// Apply the exact slice without rational simplification. The original denominators,
// arguments and guards must survive until their domains have been checked.
fn project(term: &mut Scalar, bindings: &Symbols) -> bool {
    match term {
        Scalar::Number(_) => true,
        Scalar::Variable(name) => {
            if let Some(value) = bindings.get(name) {
                *term = value.clone();
            }
            true
        }
        Scalar::Product(a, b) if a == b => {
            if !project(Rc::make_mut(a), bindings) {
                return false;
            }
            *term = Scalar::Power(a.clone(), Rc::new(Scalar::int(2)));
            true
        }
        Scalar::Sum(a, b)
        | Scalar::Difference(a, b)
        | Scalar::Product(a, b)
        | Scalar::Quotient(a, b)
        | Scalar::Power(a, b) => {
            project(Rc::make_mut(a), bindings) && project(Rc::make_mut(b), bindings)
        }
        // Numerical certificates and independent interpolation errors require the row evaluator.
        Scalar::Integral { .. }
        | Scalar::Call(Function::Root(_) | Function::Interp(_), _)
        | Scalar::Unsupported => false,
        Scalar::Call(_, args) => args.iter_mut().all(|arg| project(arg, bindings)),
    }
}

struct Domain<'a> {
    ranges: BTreeMap<String, Interval>,
    excluded: BTreeMap<String, BTreeSet<Q>>,
    ev: Ev<'a>,
}

impl Domain<'_> {
    fn covers(&self, term: &Scalar) -> bool {
        match term {
            Scalar::Number(_) | Scalar::Variable(_) => true,
            Scalar::Sum(a, b) | Scalar::Difference(a, b) | Scalar::Product(a, b) => {
                self.covers(a) && self.covers(b)
            }
            Scalar::Call(Function::CheckDomain, args) => args.iter().all(|arg| self.covers(arg)),
            _ => {
                if self.prove(term, None) {
                    return true;
                }
                let mut cuts = Vec::new();
                if let Scalar::Call(Function::Choice, args) = term
                    && let [guard, yes, no] = args.as_slice()
                    && let Some(name) = self.guard_cuts(guard, &mut cuts)
                {
                    return self.partition(name, cuts.iter().map(|(at, _)| at), |lo, hi| {
                        let truth = cuts.iter().all(|(at, op)| {
                            use CmpOp::*;
                            if lo < at {
                                matches!(op, Lt | Le | Ne)
                            } else if hi > at {
                                matches!(op, Gt | Ge | Ne)
                            } else {
                                matches!(op, Eq | Le | Ge)
                            }
                        });
                        if truth { yes } else { no }
                    });
                }
                self.excluded
                    .keys()
                    .any(|name| self.partition(name, std::iter::empty(), |_, _| term))
            }
        }
    }

    fn guard_cuts<'a>(&'a self, guard: &Scalar, cuts: &mut Vec<(Q, CmpOp)>) -> Option<&'a str> {
        let Scalar::Call(function, sides) = guard else {
            return None;
        };
        let [a, b] = sides.as_slice() else {
            return None;
        };
        let op = match *function {
            Function::And => {
                let name = self.guard_cuts(a, cuts)?;
                return (name == self.guard_cuts(b, cuts)?).then_some(name);
            }
            Function::Compare(op) => op,
            _ => return None,
        };
        let variable = |name: &str| {
            Ok(self
                .ranges
                .keys()
                .position(|n| n == name)
                .map(|i| MPoly::var(i as u64)))
        };
        let polynomial = |term| calculus_value(term, &variable, &self.ev).ok();
        let difference = polynomial(a)?.sub(&polynomial(b)?)?;
        let (axis, at, op) = if let Some((constant, terms)) = affine(&difference)
            && let [(axis, slope)] = terms.as_slice()
        {
            (
                *axis,
                -constant / slope,
                if slope.is_negative() { reverse(op) } else { op },
            )
        } else {
            let q = quadratic(&difference)?;
            if !q.squared.is_zero() || !matches!(op, CmpOp::Eq | CmpOp::Ne) {
                return None;
            }
            (q.axis, q.center, op)
        };
        cuts.push((at, op));
        Some(self.ranges.keys().nth(axis)?)
    }

    fn prove(&self, term: &Scalar, piece: Option<(&str, Interval)>) -> bool {
        term.defined_over(self.ranges.iter().map(|(name, range)| {
            if let Some((axis, subrange)) = &piece
                && name == axis
            {
                (name.clone(), subrange.clone(), subrange.is_point())
            } else {
                (name.clone(), range.clone(), true)
            }
        }))
    }

    // One axis at a time, keeping all other coordinates unrestricted. The cuts
    // and the open intervals between them cover every admissible value.
    fn partition<'a, 'b>(
        &'a self,
        name: &str,
        boundaries: impl Iterator<Item = &'a Q>,
        select: impl Fn(&Q, &Q) -> &'b Scalar,
    ) -> bool {
        let Some(range) = self.ranges.get(name) else {
            return false;
        };
        let excluded = self.excluded.get(name);
        let cuts: BTreeSet<_> = [&range.lo, &range.hi]
            .into_iter()
            .chain(excluded.into_iter().flatten())
            .chain(boundaries)
            .filter(|&at| range.lo <= *at && *at <= range.hi)
            .collect();
        let check = |lo: &Q, hi: &Q| {
            self.prove(
                select(lo, hi),
                Some((name, Interval::new(lo.clone(), hi.clone()))),
            )
        };
        let mut previous = None;
        for at in cuts {
            if let Some(lo) = previous
                && !check(lo, at)
            {
                return false;
            }
            if excluded.is_some_and(|cuts| cuts.contains(at)) {
                if range.is_point() {
                    return false;
                }
            } else if !check(at, at) {
                return false;
            }
            previous = Some(at);
        }
        true
    }
}
