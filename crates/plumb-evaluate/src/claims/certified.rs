//! `surrogate_certificate`: a claim about the solution an `ode` premise certifies, read as
//! `<premise>.<state>(t, p, ...)`. Each read becomes the surrogate of the piece containing `t` plus
//! an offset bounded by that piece's error bound, and the claim is then an interval enclosure over
//! the offsets. Reads of one state at the same arguments share one offset, because they are one
//! value of the solution.

use super::ode::show;
use super::*;
use plumb_syntax::ast::{Ident, Ode};
use plumb_syntax::ir::CertifiedState;
use plumb_syntax::span::Span;

type Lowering<T> = Result<T, Box<Disposition>>;

/// A `forall` variable of the claim and its exact box.
type Binders = Vec<(String, Option<(Q, Q)>)>;

struct Tube<'c, 'a> {
    program: &'a ResolvedProgram,
    expand: &'c Expand<'a>,
    /// One bounded offset per distinct read: its variable and its error bound.
    offsets: Vec<(Ident, Expr)>,
    /// What each offset bounds, for the receipt.
    reads: Vec<String>,
    keys: BTreeMap<String, usize>,
}

impl<'a> Checker<'a> {
    pub(super) fn surrogate_certificate(&self, measures: &mut Measures) -> Disposition {
        let Goal::Prop(goal) = &self.claim.goal else {
            return blocked(
                RefusalReason::Unsupported,
                "surrogate_certificate takes a proposition about certified ODE states",
            );
        };
        let expand = self.expand();
        let mut tube = Tube {
            program: self.program,
            expand: &expand,
            offsets: Vec::new(),
            reads: Vec::new(),
            keys: BTreeMap::new(),
        };
        let mut prop = goal.clone();
        if let Err(disposition) = tube.prop(&mut prop, &mut Vec::new()) {
            return *disposition;
        }
        for (k, read) in tube.reads.iter().enumerate() {
            measures.insert(format!("read.{k}"), read.clone());
        }
        let prop = tube.wrap(prop);
        let mut claim = self.claim.clone();
        claim.goal = Goal::Prop(prop);
        "interval_enclosure".clone_into(&mut claim.method.name.text);
        Checker {
            claim: &claim,
            ..*self
        }
        .run(measures)
    }
}

impl Tube<'_, '_> {
    fn exact(&self, expr: &Expr) -> Option<Q> {
        self.expand
            .scalar(expr, &Scope::default())
            .and_then(|value| value.exact())
    }

    /// The offsets bind outermost, so the claim's `forall` variables cannot capture their bounds.
    fn wrap(&self, prop: Prop) -> Prop {
        self.offsets.iter().rev().fold(prop, |body, (var, bound)| {
            let span = bound.span;
            Prop::Forall {
                var: var.clone(),
                domain: Domain::Interval {
                    lo: Expr {
                        kind: ExprKind::Unary {
                            op: UnOp::Neg,
                            operand: Box::new(bound.clone()),
                        },
                        span,
                    },
                    lo_closed: true,
                    hi: bound.clone(),
                    hi_closed: true,
                },
                body: Box::new(body),
            }
        })
    }

    fn prop(&mut self, prop: &mut Prop, binders: &mut Binders) -> Lowering<()> {
        match prop {
            Prop::Forall { var, domain, body } => {
                let range = match domain {
                    Domain::Interval { lo, hi, .. } => {
                        self.expr(lo, binders)?;
                        self.expr(hi, binders)?;
                        self.exact(lo).zip(self.exact(hi))
                    }
                    Domain::Family(_) => None,
                };
                binders.push((var.text.clone(), range));
                let result = self.prop(body, binders);
                binders.pop();
                result
            }
            Prop::Holds(expr) => self.expr(expr, binders),
            _ => Err(Box::new(blocked(
                RefusalReason::Unsupported,
                "surrogate_certificate takes `forall` boxes around a comparison",
            ))),
        }
    }

    fn expr(&mut self, expr: &mut Expr, binders: &Binders) -> Lowering<()> {
        if let ExprKind::Call { callee, args } = &expr.kind
            && let Some(read) = self.program.certified_state(callee)
        {
            *expr = self.read(&read, args, binders, expr.span)?;
            return Ok(());
        }
        match &mut expr.kind {
            ExprKind::Unary { operand, .. } => self.expr(operand, binders),
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs, binders)?;
                self.expr(rhs, binders)
            }
            ExprKind::Chain { first, links } => {
                self.expr(first, binders)?;
                links
                    .iter_mut()
                    .try_for_each(|(_, link)| self.expr(link, binders))
            }
            ExprKind::Call { args, .. } => args
                .iter_mut()
                .try_for_each(|arg| self.expr(&mut arg.value, binders)),
            ExprKind::If { guard, yes, no } => {
                self.expr(guard, binders)?;
                self.expr(yes, binders)?;
                self.expr(no, binders)
            }
            ExprKind::Array(items) => items
                .iter_mut()
                .try_for_each(|item| self.expr(item, binders)),
            ExprKind::Subscript { base, index } => {
                self.expr(base, binders)?;
                self.expr(index, binders)
            }
            ExprKind::Index { base, .. } => self.expr(base, binders),
            // A read below a local binder could depend on it.
            ExprKind::Let { value, body, .. } => {
                self.expr(value, binders)?;
                self.unread(body)
            }
            ExprKind::Deriv { body, .. } | ExprKind::Fold { body, .. } => self.unread(body),
            ExprKind::Lookup {
                table,
                predicate,
                body,
                ..
            } => {
                self.expr(table, binders)?;
                self.unread(predicate)?;
                self.unread(body)
            }
            ExprKind::RowIndex { table, index } => {
                self.expr(table, binders)?;
                self.expr(index, binders)
            }
            ExprKind::Number(_)
            | ExprKind::Quantity { .. }
            | ExprKind::Str(_)
            | ExprKind::Name(_)
            | ExprKind::Error => Ok(()),
        }
    }

    fn unread(&self, expr: &Expr) -> Lowering<()> {
        let mut nested = None;
        plumb_syntax::ast::walk_expression_names(
            expr,
            &mut Vec::new(),
            true,
            None,
            &mut |path, _| {
                if nested.is_none() && self.program.certified_state(path).is_some() {
                    nested = Some(path.dotted());
                }
            },
        );
        match nested {
            Some(path) => Err(Box::new(blocked(
                RefusalReason::Unsupported,
                &format!(
                    "`{path}` is read under a `let`, a fold, a lookup or a derivative; read it at the top level of the claim"
                ),
            ))),
            None => Ok(()),
        }
    }

    /// `surrogate(t, p) + offset`, with the arguments bound before the premise's own names so they
    /// cannot capture each other.
    fn read(
        &mut self,
        read: &CertifiedState<'_>,
        args: &[Arg],
        binders: &Binders,
        span: Span,
    ) -> Lowering<Expr> {
        let name = format!("{}.{}", read.premise.name, read.state);
        let refuse = |reason, detail: String| Err(Box::new(blocked(reason, &detail)));
        let [time, params @ ..] = args else {
            return refuse(
                RefusalReason::Unsupported,
                format!("`{name}` needs the time to read"),
            );
        };
        let Some(t) = self.exact(&time.value) else {
            return refuse(
                RefusalReason::Unsupported,
                format!("`{name}` is read at a time that is not an exact constant"),
            );
        };
        for ((var, domain), arg) in read.params.iter().zip(params) {
            self.parameter(&name, var, domain, &arg.value, binders)?;
        }
        let (surrogate, error) = self.piece(read.ode, read.state, &t, &name)?;
        let own: Vec<&str> = std::iter::once(read.ode.var.text.as_str())
            .chain(read.params.iter().map(|(var, _)| var.text.as_str()))
            .collect();
        let mut captured = None;
        plumb_syntax::ast::free_names(surrogate, &mut own.clone(), &mut |path, _| {
            if let [segment] = path.segments.as_slice()
                && binders.iter().any(|(binder, _)| *binder == segment.text)
            {
                captured.get_or_insert_with(|| segment.text.clone());
            }
        });
        if let Some(binder) = captured {
            return refuse(
                RefusalReason::Unsupported,
                format!(
                    "the surrogate of `{name}` reads `{binder}`, which a `forall` of the claim rebinds; rename the claim's variable"
                ),
            );
        }
        let key = format!(
            "{name}({})",
            args.iter()
                .map(|arg| plumb_syntax::parser::expr_text(&arg.value, 0))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let next = self.offsets.len();
        let k = *self.keys.entry(key.clone()).or_insert(next);
        if k == next {
            self.reads.push(format!(
                "{key} within {}",
                plumb_syntax::parser::expr_text(error, 0)
            ));
            let suffix = if k == 0 {
                String::new()
            } else {
                format!("_{k}")
            };
            self.offsets.push((
                Ident {
                    text: format!("@{}_error{suffix}", read.state),
                    span,
                },
                error.clone(),
            ));
        }
        let local = |text: String| Ident { text, span };
        let mut value = surrogate.clone();
        let names = std::iter::once(&read.ode.var).chain(read.params.iter().map(|(var, _)| *var));
        for (i, var) in names.enumerate().collect::<Vec<_>>().into_iter().rev() {
            value = let_in(
                local(var.text.clone()),
                name_expr(format!("@arg{i}"), span),
                value,
            );
        }
        for (i, arg) in args.iter().enumerate().rev() {
            value = let_in(local(format!("@arg{i}")), arg.value.clone(), value);
        }
        Ok(Expr {
            kind: ExprKind::Binary {
                op: BinOp::Add,
                lhs: Box::new(value),
                rhs: Box::new(name_expr(self.offsets[k].0.text.clone(), span)),
            },
            span,
        })
    }

    /// A parameter is a constant or a `forall` variable of the claim, inside the premise's box.
    fn parameter(
        &self,
        name: &str,
        var: &Ident,
        domain: &Domain,
        arg: &Expr,
        binders: &Binders,
    ) -> Lowering<()> {
        let range = match &arg.kind {
            ExprKind::Name(path) if path.segments.len() == 1 => binders
                .iter()
                .rev()
                .find(|(binder, _)| *binder == path.segments[0].text)
                .map(|(_, range)| range.clone()),
            _ => None,
        };
        let range = match range {
            Some(range) => range,
            None => self.exact(arg).map(|q| (q.clone(), q)),
        };
        let Some((lo, hi)) = range else {
            return Err(Box::new(blocked(
                RefusalReason::Unsupported,
                &format!(
                    "pass `{}` of `{name}` an exact constant or a `forall` variable of the claim with an exact box",
                    var.text
                ),
            )));
        };
        let Domain::Interval {
            lo: plo,
            lo_closed,
            hi: phi,
            hi_closed,
        } = domain
        else {
            return Err(Box::new(blocked(
                RefusalReason::Unsupported,
                &format!("`{}` of `{name}` ranges over a table", var.text),
            )));
        };
        let (Some(plo), Some(phi)) = (self.exact(plo), self.exact(phi)) else {
            return Err(Box::new(blocked(
                RefusalReason::Unsupported,
                &format!("the certified box of `{}` is not exact", var.text),
            )));
        };
        let above = if *lo_closed { lo >= plo } else { lo > plo };
        let below = if *hi_closed { hi <= phi } else { hi < phi };
        if above && below {
            return Ok(());
        }
        Err(Box::new(blocked(
            RefusalReason::DomainViolation,
            &format!(
                "`{}` of `{name}` ranges over [{}, {}], outside the certified box [{}, {}]",
                var.text,
                show(&lo),
                show(&hi),
                show(&plo),
                show(&phi)
            ),
        )))
    }

    /// The piece containing `t`, the state's surrogate on it and its error bound.
    fn piece<'o>(
        &self,
        ode: &'o Ode,
        state: &str,
        t: &Q,
        name: &str,
    ) -> Lowering<(&'o Expr, &'o Expr)> {
        let inexact = || {
            Box::new(blocked(
                RefusalReason::Unsupported,
                &format!("the certified interval and pieces of `{name}` must have exact ends"),
            ))
        };
        let Domain::Interval { lo, hi, .. } = &ode.domain else {
            return Err(inexact());
        };
        let whole = self.exact(lo).zip(self.exact(hi)).ok_or_else(inexact)?;
        for piece in &ode.pieces {
            let (a, b) = match &piece.on {
                Some(on) => self
                    .exact(&on.lo)
                    .zip(self.exact(&on.hi))
                    .ok_or_else(inexact)?,
                None => whole.clone(),
            };
            if !(a <= *t && *t <= b) {
                continue;
            }
            let Some(surrogate) = piece.surrogates.iter().find(|s| s.state.text == state) else {
                break;
            };
            let Some(bounds) = Ode::bounds(piece, surrogate) else {
                break;
            };
            if self.exact(&bounds.error).is_none() {
                return Err(Box::new(blocked(
                    RefusalReason::Unsupported,
                    &format!("the error bound of `{name}` must be an exact constant"),
                )));
            }
            return Ok((&surrogate.value, &bounds.error));
        }
        Err(Box::new(blocked(
            RefusalReason::DomainViolation,
            &format!(
                "`{name}` is read at {}, outside the certified interval [{}, {}]",
                show(t),
                show(&whole.0),
                show(&whole.1)
            ),
        )))
    }
}

fn let_in(var: Ident, value: Expr, body: Expr) -> Expr {
    let span = body.span;
    Expr {
        kind: ExprKind::Let {
            var,
            value: Box::new(value),
            body: Box::new(body),
        },
        span,
    }
}

fn name_expr(text: String, span: Span) -> Expr {
    Expr {
        kind: ExprKind::Name(Path::named(&text, span)),
        span,
    }
}
