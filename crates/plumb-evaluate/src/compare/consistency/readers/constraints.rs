use super::*;

#[derive(Clone, Copy)]
struct Relation<'a> {
    left: &'a Expr,
    op: CmpOp,
    right: &'a Expr,
}

type Bounds = BTreeMap<(usize, usize, Q, Q), CmpOp>;

pub(super) struct Product {
    pub(super) output: usize,
    pub(super) inputs: [usize; 2],
    pub(super) offset: Q,
    pub(super) scale: Q,
}

impl Product {
    pub(super) fn range(&self, axes: &[Interval]) -> Interval {
        let [a, b] = self.inputs;
        affine_range(&axes[a].mul(&axes[b]), &self.offset, &self.scale)
    }
}

impl Slice {
    pub(super) fn apply_constraints(
        &mut self,
        ev: Ev<'_>,
        theory: &ResolvedTheory,
        wanted: &BTreeSet<&str>,
    ) -> Option<()> {
        if theory.constraints.is_empty() && self.controls.is_empty() {
            return Some(());
        }
        let domains = self.domains(ev.cx.program, theory);
        let mut pending = domains
            .iter()
            .flat_map(|&owner| {
                let at = Ev {
                    theory: Some(owner),
                    ..ev
                };
                owner.constraints.iter().map(move |c| (at, &c.predicate))
            })
            .rev()
            .collect::<Vec<_>>();
        let mut relations = Vec::new();
        let mut unsupported = false;
        while let Some((at, predicate)) = pending.pop() {
            match &predicate.kind {
                ExprKind::Binary {
                    op: BinOp::And,
                    lhs,
                    rhs,
                } => {
                    pending.extend([(at, rhs.as_ref()), (at, lhs.as_ref())]);
                }
                ExprKind::Chain { first, links } => {
                    let mut left = first.as_ref();
                    for &(op, ref right) in links {
                        relations.push((at, Relation { left, op, right }));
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
            relations.retain(|(at, relation)| self.restrict(*at, *relation, &mut bounds).is_none());
            if relations.len() == before {
                break;
            }
        }
        if !unsupported && let [(at, relation)] = relations.as_slice() {
            self.product = self.solve_product(*at, *relation, wanted);
        }
        if unsupported || (!relations.is_empty() && self.product.is_none()) {
            self.unresolved.extend(
                domains
                    .iter()
                    .flat_map(|owner| domain_parameters_read(&ev.cx.program.resolved, owner))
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
            && self.admitted(ev.cx, theory, &self.values(&self.outer)) == Some(false)
        {
            return None;
        }
        Some(())
    }

    // Eliminating z = c + k*x*y leaves x and y independent only if the
    // entire image is admitted. Never choose a direction for probing z itself.
    fn solve_product(
        &self,
        ev: Ev<'_>,
        relation: Relation<'_>,
        wanted: &BTreeSet<&str>,
    ) -> Option<Product> {
        if relation.op != CmpOp::Eq {
            return None;
        }
        let globals = self.polynomials(ev.cx);
        let graph = GraphEval::new(ev, ev.theory, &globals);
        let diff = relation.difference(&graph)?;
        let (mut output, mut inputs, mut constant) = (None, None, q_zero());
        for (term, coefficient) in diff.0 {
            match term.as_slice() {
                [] => constant = coefficient,
                [(i, 1)] if output.is_none() => output = Some((*i as usize, coefficient)),
                [(x, 1), (y, 1)] if inputs.is_none() => {
                    inputs = Some(([*x as usize, *y as usize], coefficient))
                }
                _ => return None,
            }
        }
        let (output, a) = output?;
        let (inputs, b) = inputs?;
        if inputs.contains(&output) || self.axes(wanted).contains(&output) {
            return None;
        }
        let product = Product {
            output,
            inputs,
            offset: -constant / &a,
            scale: -b / a,
        };
        let image = product.range(&self.outer);
        let mut allowed = self.outer[output].clone();
        for (c, bound) in self.coordinates.iter().zip(&self.params.inner) {
            if c.axis == output {
                allowed = allowed.intersection(&c.inverse(bound))?;
            }
        }
        (allowed.lo <= image.lo && image.hi <= allowed.hi).then_some(product)
    }

    fn restrict(&mut self, ev: Ev<'_>, relation: Relation<'_>, bounds: &mut Bounds) -> Option<()> {
        let globals = self.polynomials(ev.cx);
        let graph = GraphEval::new(ev, ev.theory, &globals);
        let diff = relation.difference(&graph)?;
        let op = relation.op;
        let Some((constant, terms)) = affine(&diff) else {
            let q = quadratic(&diff)?;
            if !q.squared.is_zero() {
                return None;
            }
            // A square can fix its only zero or exclude just that point.
            match if q.leading.is_negative() {
                reverse(op)
            } else {
                op
            } {
                CmpOp::Ge => return Some(()),
                CmpOp::Eq | CmpOp::Le => {
                    self.outer[q.axis] =
                        self.outer[q.axis].intersection(&Interval::point(q.center))?;
                    return Some(());
                }
                CmpOp::Gt | CmpOp::Ne => {
                    self.excluded.insert((q.axis, q.center));
                    return Some(());
                }
                CmpOp::Lt => return None,
            }
        };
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
                if matches!(op, CmpOp::Ne | CmpOp::Gt | CmpOp::Lt) {
                    self.excluded.insert((*i, bound.clone()));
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
