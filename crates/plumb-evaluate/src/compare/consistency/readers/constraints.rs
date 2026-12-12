use super::*;

#[derive(Clone, Copy)]
struct Relation<'a> {
    left: &'a Expr,
    op: CmpOp,
    right: &'a Expr,
}

type Bounds = BTreeMap<(usize, usize, Q, Q), CmpOp>;

impl Slice {
    pub(super) fn apply_constraints(&mut self, ev: Ev<'_>, theory: &ResolvedTheory) -> Option<()> {
        if theory.constraints.is_empty() {
            return Some(());
        }
        let mut pending = theory
            .constraints
            .iter()
            .rev()
            .map(|c| &c.predicate)
            .collect::<Vec<_>>();
        let mut relations = Vec::new();
        let mut unsupported = false;
        while let Some(predicate) = pending.pop() {
            match &predicate.kind {
                ExprKind::Binary {
                    op: BinOp::And,
                    lhs,
                    rhs,
                } => {
                    pending.extend([rhs.as_ref(), lhs.as_ref()]);
                }
                ExprKind::Chain { first, links } => {
                    let mut left = first.as_ref();
                    for &(op, ref right) in links {
                        relations.push(Relation { left, op, right });
                        left = right;
                    }
                }
                _ => unsupported = true,
            }
        }
        // A later relation may identify axes or fix a coefficient in an earlier one.
        while !relations.is_empty() {
            let before = relations.len();
            let mut bounds = Bounds::new();
            relations.retain(|relation| self.restrict(ev, *relation, &mut bounds).is_none());
            if relations.len() == before {
                break;
            }
        }
        if unsupported || !relations.is_empty() {
            self.unresolved.extend(
                domain_parameters_read(&ev.cx.program.resolved, theory)
                    .into_iter()
                    .map(str::to_owned),
            );
        }
        self.conditioned |= self.outer != self.params.outer
            || self
                .coordinates
                .iter()
                .enumerate()
                .any(|(i, c)| c.axis != i);
        // An open endpoint or a != cut kept in a closed projection may have
        // become the entire slice after another relation was applied.
        if self.outer.iter().any(Interval::is_point)
            && self
                .params
                .domain_truth(ev.cx, Some(theory), &self.values(&self.outer))
                == Some(false)
        {
            return None;
        }
        Some(())
    }

    fn restrict(&mut self, ev: Ev<'_>, relation: Relation<'_>, bounds: &mut Bounds) -> Option<()> {
        let globals = self.polynomials(ev.cx);
        let graph = GraphEval::new(ev, ev.theory, &globals);
        let diff = relation.difference(&graph)?;
        let (constant, terms) = affine(&diff)?;
        let op = relation.op;
        match terms.as_slice() {
            [] => {
                return (Interval::point(constant).compare(op, &Interval::zero()) == Some(true))
                    .then_some(());
            }
            [(i, a)] => {
                let bound = -constant / a;
                let op = if a.is_negative() { reverse(op) } else { op };
                if self.outer[*i].compare(op, &Interval::point(bound.clone())) == Some(false) {
                    return None;
                }
                self.outer[*i] = self.outer[*i].restrict(op, &bound, true);
            }
            [(i, a), (j, b)] => {
                let link = Coordinate {
                    axis: *i,
                    offset: -constant / b,
                    slope: -a / b,
                };
                if op != CmpOp::Eq {
                    if !matches!(op, CmpOp::Le | CmpOp::Ge) {
                        return None;
                    }
                    // Normalize both weak inequalities as bounds on the same axis.
                    let key = (*i, *j, link.offset.clone(), link.slope.clone());
                    let op = if b.is_negative() { reverse(op) } else { op };
                    if bounds.insert(key, op) != Some(reverse(op)) {
                        return None;
                    }
                }
                self.outer[*i] = self.outer[*i].intersection(&link.inverse(&self.outer[*j]))?;
                for c in self.coordinates.iter_mut().filter(|c| c.axis == *j) {
                    c.axis = *i;
                    c.offset += &c.slope * &link.offset;
                    c.slope *= &link.slope;
                }
            }
            _ => return None,
        }
        Some(())
    }
}

impl Relation<'_> {
    fn difference(self, graph: &GraphEval<MPoly>) -> Option<MPoly> {
        let eval = |expr: &Expr| graph.eval(expr, &Env::new()).ok();
        let left = eval(self.left)?;
        let right = eval(self.right)?;
        let diff = left.sub(&right)?;
        if self.op != CmpOp::Eq || affine(&diff).is_some() {
            return Some(diff);
        }

        // Every positive integer power has a unique real zero. Only odd
        // powers are injective without an additional sign restriction.
        let power = |expr: &Expr| {
            let ExprKind::Binary {
                op: BinOp::Pow,
                lhs,
                rhs,
            } = &expr.kind
            else {
                return None;
            };
            let n = eval(rhs)?.constant()?.exact()?.clone();
            (n.is_integer() && n.is_positive()).then_some((eval(lhs)?, n))
        };
        match (power(self.left), power(self.right)) {
            (Some((a, _)), _) if right.0.is_empty() => Some(a),
            (_, Some((b, _))) if left.0.is_empty() => Some(b),
            (Some((a, p)), Some((b, q))) if p == q && p.numer().bit(0) => a.sub(&b),
            _ => Some(diff),
        }
    }
}
