//! `ode_enclosure`: a claim about the solution an `ode` premise certifies, read as
//! `<premise>.<state>(t, p, ...)`. Each read becomes the surrogate of the piece containing `t` plus
//! an offset bounded by that piece's error bound, and the claim is then an interval enclosure over
//! the offsets. Reads of one state at the same arguments share one offset, because they are one
//! value of the solution. `t` may depend on the claim's `forall` variables: it is enclosed once
//! over their boxes, the enclosure must lie in the certified interval, and where it crosses knots
//! the read becomes `if t <= knot then ... else ...` with one offset per piece, so every `t` reads
//! the earlier piece whose closed span contains it.

use super::ode::{bind, show};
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
    keys: BTreeMap<ReadKey<'a>, usize>,
    inputs: BTreeMap<String, Input<'a>>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct ReadKey<'a> {
    premise: &'a str,
    state: &'a str,
    args: Rc<[Scalar]>,
    piece: usize,
}

/// Private functions and exact bounds available only in the rewritten comparison.
pub(super) struct Inputs<'a> {
    pub(super) functions: BTreeMap<String, Input<'a>>,
    pub(super) offsets: BTreeSet<String>,
}

pub(super) enum Input<'a> {
    Bound(Q),
    RepeatedDifference,
    Surrogate {
        body: &'a Expr,
        coordinates: Vec<(usize, &'a str)>,
    },
}

impl Input<'_> {
    pub(super) fn apply(
        &self,
        expand: &Expand<'_>,
        arguments: Arguments<'_>,
        caller: &Scope<'_>,
        depth: u32,
    ) -> Option<Scalar> {
        let (body, coordinates, args) = match (self, arguments) {
            (Self::Bound(q), Arguments::Reference) => return Some(Scalar::Number(q.clone())),
            (Self::RepeatedDifference, Arguments::Call([lhs, rhs])) => {
                // The identity is exact only where both original reads are defined.
                return Some(Scalar::Call(
                    Function::CheckDomain,
                    vec![
                        expand.expr(&lhs.value, caller, depth)?,
                        expand.expr(&rhs.value, caller, depth)?,
                        Scalar::int(0),
                    ],
                ));
            }
            (Self::Surrogate { body, coordinates }, Arguments::Call(args)) => {
                (body, coordinates, args)
            }
            _ => return None,
        };
        let mut frame = caller.global();
        let inputs = caller.unpruned_call_inputs(body);
        for &(i, name) in coordinates {
            let value = expand.expr(&args.get(i)?.value, &inputs, depth)?;
            frame.locals.insert(name.to_owned(), value);
        }
        // As for a definition, take partial derivatives before substituting aliased actuals.
        expand.framed_call(body, &frame, depth)
    }
}

/// One piece a read falls on and the error bound evaluated in the premise's scope.
struct Reading<'o> {
    piece: usize,
    span: (Q, Q),
    surrogate: &'o Expr,
    error: &'o Expr,
    bound: Q,
}

// Argument zero is time, but the ODE binds it inside all the parameter quantifiers.
fn coordinates<'a>(read: &CertifiedState<'a>) -> impl Iterator<Item = (usize, &'a str)> {
    read.params
        .iter()
        .enumerate()
        .map(|(i, (var, _))| (i + 1, var.text.as_str()))
        .chain([(0, read.ode.var.text.as_str())])
}

// A value enclosure supplies no bound on a derivative. Follow aliases through
// their lexical scopes, including a let that rebinds its own input name.
fn differentiated(expr: &Expr, aliases: &BTreeSet<&str>) -> bool {
    if aliases.is_empty() {
        return false;
    }
    let reads = |e: &Expr| aliases.iter().any(|name| e.reads(name));
    let shadow = |var: &Ident| {
        let mut inner = aliases.clone();
        inner.remove(var.text.as_str());
        inner
    };
    match &expr.kind {
        ExprKind::Deriv { .. } => reads(expr),
        ExprKind::Let { var, value, body } => {
            let mut inner = shadow(var);
            if reads(value) {
                inner.insert(&var.text);
            }
            differentiated(value, aliases) || differentiated(body, &inner)
        }
        ExprKind::Fold {
            var, over, body, ..
        } => differentiated(over, aliases) || differentiated(body, &shadow(var)),
        ExprKind::Lookup {
            var,
            table,
            predicate,
            body,
        } => {
            let inner = shadow(var);
            differentiated(table, aliases)
                || differentiated(predicate, &inner)
                || differentiated(body, &inner)
        }
        _ => expr.any_child(&|child| differentiated(child, aliases)),
    }
}

impl<'a> Checker<'a> {
    pub(super) fn ode_enclosure(&self, measures: &mut Measures) -> Disposition {
        let Goal::Prop(goal) = &self.claim.goal else {
            return blocked(
                RefusalReason::Unsupported,
                "ode_enclosure takes a proposition about certified ODE states",
            );
        };
        let expand = self.expand();
        let mut tube = Tube {
            program: self.program,
            expand: &expand,
            offsets: Vec::new(),
            reads: Vec::new(),
            keys: BTreeMap::new(),
            inputs: BTreeMap::new(),
        };
        let mut prop = goal.clone();
        let lowered = tube.prop(&mut prop, &mut Vec::new());
        if let Some(disposition) = expand.guards.disposition().or_else(|| expand.limit()) {
            return disposition;
        }
        let measured_difference = match lowered {
            Ok(difference) => difference,
            Err(disposition) => return *disposition,
        };
        for (k, read) in tube.reads.iter().enumerate() {
            measures.insert(format!("read.{k}"), read.clone().into());
        }
        let prop = tube.wrap(prop);
        let mut claim = self.claim.clone();
        claim.goal = Goal::Prop(prop);
        "interval_enclosure".clone_into(&mut claim.method.name.text);
        let inputs = Inputs {
            functions: tube.inputs,
            offsets: tube.offsets.into_iter().map(|(var, _)| var.text).collect(),
        };
        let disposition = Checker {
            certified: Some(&inputs),
            claim: &claim,
            ..*self
        }
        .run(measures);
        if measured_difference && let Some(value) = measures.remove("value") {
            measures.insert("difference".into(), value);
        }
        disposition
    }
}

impl<'a> Tube<'_, 'a> {
    fn exact(&self, expr: &Expr, scope: &Scope<'a>) -> Option<Q> {
        self.expand
            .scalar(expr, scope)
            .and_then(|value| value.exact())
    }

    fn bound(&mut self, q: &Q, span: Span) -> Expr {
        let name = format!("@bound:{}", self.inputs.len());
        self.inputs.insert(name.clone(), Input::Bound(q.clone()));
        name_expr(name, span)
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

    fn prop(&mut self, prop: &mut Prop, binders: &mut Binders) -> Lowering<bool> {
        match prop {
            Prop::Forall { var, domain, body } => {
                let range = match domain {
                    Domain::Interval { lo, hi, .. } => {
                        self.expr(lo, binders)?;
                        self.expr(hi, binders)?;
                        let caller = self.caller(binders);
                        self.exact(lo, &caller).zip(self.exact(hi, &caller))
                    }
                    Domain::Family(_) => None,
                };
                binders.push((var.text.clone(), range));
                let result = self.prop(body, binders);
                binders.pop();
                result
            }
            Prop::Holds(Expr {
                kind: ExprKind::Chain { first, links },
                ..
            }) => self.comparison(first, links, binders),
            Prop::Holds(expr) => self.expr(expr, binders).map(|_| false),
            _ => Err(Box::new(blocked(
                RefusalReason::Unsupported,
                "ode_enclosure takes `forall` boxes around a comparison",
            ))),
        }
    }

    fn state_call<'e>(&self, expr: &'e Expr) -> Option<(CertifiedState<'a>, &'e [Arg])> {
        let ExprKind::Call { callee, args } = &expr.kind else {
            return None;
        };
        Some((self.program.certified_state(callee)?, args))
    }

    /// True when the comparison encloses the difference instead of the original left side.
    fn comparison(
        &mut self,
        first: &mut Expr,
        links: &mut [(CmpOp, Expr)],
        binders: &Binders,
    ) -> Lowering<bool> {
        if let [(_, rhs)] = links {
            if let Some(difference) = self.difference(first, rhs, binders)? {
                *first = difference;
                *rhs = self.bound(&q_zero(), rhs.span);
                return Ok(true);
            }
        } else {
            self.expr(first, binders)?;
            for (_, link) in links {
                self.expr(link, binders)?;
            }
        }
        Ok(false)
    }

    /// Lower both operands. Only matching offsets on every piece identify one solution value.
    fn difference(
        &mut self,
        lhs: &mut Expr,
        rhs: &mut Expr,
        binders: &Binders,
    ) -> Lowering<Option<Expr>> {
        let (Some((a, xs)), Some((b, ys))) = (self.state_call(lhs), self.state_call(rhs)) else {
            self.expr(lhs, binders)?;
            self.expr(rhs, binders)?;
            return Ok(None);
        };
        let (left, left_ids) = self.read(&a, xs, binders, lhs.span)?;
        let (right, right_ids) = self.read(&b, ys, binders, rhs.span)?;
        if left_ids != right_ids {
            *lhs = left;
            *rhs = right;
            return Ok(None);
        }
        let name = "@repeated_difference";
        self.inputs.insert(name.into(), Input::RepeatedDifference);
        Ok(Some(Expr {
            kind: ExprKind::Call {
                callee: Path::named(name, lhs.span),
                args: [left, right]
                    .into_iter()
                    .map(|value| Arg { name: None, value })
                    .collect(),
            },
            span: lhs.span,
        }))
    }

    fn expr(&mut self, expr: &mut Expr, binders: &Binders) -> Lowering<()> {
        if let Some((read, args)) = self.state_call(expr) {
            *expr = self.read(&read, args, binders, expr.span)?.0;
            return Ok(());
        }
        match &mut expr.kind {
            ExprKind::Unary { operand, .. } => self.expr(operand, binders),
            ExprKind::Binary {
                op: BinOp::Sub,
                lhs,
                rhs,
            } => {
                if let Some(difference) = self.difference(lhs, rhs, binders)? {
                    *expr = difference;
                }
                Ok(())
            }
            ExprKind::Binary { lhs, rhs, .. } => {
                self.expr(lhs, binders)?;
                self.expr(rhs, binders)
            }
            ExprKind::Chain { first, links } => self.comparison(first, links, binders).map(drop),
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
            ExprKind::Let { var, value, body } => {
                if body.contains_derivative()
                    && differentiated(body, &BTreeSet::from([var.text.as_str()]))
                {
                    self.unread(value)?;
                }
                self.expr(value, binders)?;
                self.unread(body)
            }
            ExprKind::Deriv { body, .. } => self.unread(body),
            ExprKind::Fold { over, body, .. } => {
                self.unread(over)?;
                self.unread(body)
            }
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
            | ExprKind::Hole(_)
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
    /// cannot capture each other. Across knots, the earlier piece whose span contains `t` is read.
    fn read(
        &mut self,
        read: &CertifiedState<'a>,
        args: &[Arg],
        binders: &Binders,
        span: Span,
    ) -> Lowering<(Expr, Vec<usize>)> {
        let name = format!("{}.{}", read.premise.name, read.state);
        let [time, params @ ..] = args else {
            return Err(Box::new(blocked(
                RefusalReason::Unsupported,
                &format!("`{name}` needs the time to read"),
            )));
        };
        let caller = self.caller(binders);
        let mut premise = Scope::default();
        let mut inputs = Vec::with_capacity(args.len());
        for (i, ((var, domain), arg)) in read.params.iter().zip(params).enumerate() {
            let (value, (lo, hi)) =
                self.parameter(&name, var, domain, &arg.value, &caller, &premise)?;
            bind(
                &mut premise,
                &var.text,
                &format!("@ode:{}@{i}", var.text),
                &lo,
                &hi,
            );
            inputs.push(value);
        }
        let (time, at) = self.time(&name, &time.value, &caller)?;
        // Only the key is normalized. Both original expressions are checked and
        // evaluated, including domain guards and any piece selection.
        let mut uncertain = false;
        time.visit_while(&mut |s| {
            uncertain |= s.uncertain_interpolation();
            !uncertain
        });
        let inputs = (!uncertain).then(|| {
            let time = if at.0 == at.1 {
                Scalar::Number(at.0.clone())
            } else {
                Ratio::of(&time).map_or(time, |r| r.expression())
            };
            inputs.insert(0, time);
            Rc::<[Scalar]>::from(inputs)
        });
        let readings = self.pieces(read.ode, read.state, &at, &name, &premise)?;
        let own: Vec<_> = coordinates(read).map(|(_, var)| var).collect();
        let mut captured = None;
        let mut capture = |path: &Path, _: Option<&str>| {
            if let [segment] = path.segments.as_slice()
                && binders.iter().any(|(binder, _)| *binder == segment.text)
            {
                captured.get_or_insert_with(|| segment.text.clone());
            }
        };
        for reading in &readings {
            plumb_syntax::ast::free_names(reading.surrogate, &mut own.clone(), &mut capture);
        }
        if let Some(binder) = captured {
            return Err(Box::new(blocked(
                RefusalReason::Unsupported,
                &format!(
                    "the surrogate of `{name}` reads `{binder}`, which a `forall` of the claim rebinds; rename the claim's variable"
                ),
            )));
        }
        let label = format!(
            "{name}({})",
            args.iter()
                .map(|arg| plumb_syntax::parser::expr_text(&arg.value, 0))
                .collect::<Vec<_>>()
                .join(", ")
        );
        let local = |text: String| Ident { text, span };
        let mut terms = Vec::new();
        let mut offsets = Vec::with_capacity(readings.len());
        for reading in &readings {
            let key = inputs.as_ref().map(|args| ReadKey {
                premise: &read.premise.name,
                state: read.state,
                args: Rc::clone(args),
                piece: reading.piece,
            });
            let label = match readings.len() {
                1 => label.clone(),
                _ => format!(
                    "{label} on [{}, {}]",
                    q_canonical(&reading.span.0),
                    q_canonical(&reading.span.1)
                ),
            };
            let id = self.offset(key, read.state, &label, reading, span);
            offsets.push(id);
            let offset = self.offsets[id].0.text.clone();
            let callee = format!("@surrogate:{}", self.inputs.len());
            self.inputs.insert(
                callee.clone(),
                Input::Surrogate {
                    body: reading.surrogate,
                    coordinates: coordinates(read).collect(),
                },
            );
            let value = Expr {
                kind: ExprKind::Call {
                    callee: Path::named(&callee, span),
                    args: (0..args.len())
                        .map(|i| Arg {
                            name: None,
                            value: name_expr(format!("@arg{i}"), span),
                        })
                        .collect(),
                },
                span,
            };
            terms.push(Expr {
                kind: ExprKind::Binary {
                    op: BinOp::Add,
                    lhs: Box::new(value),
                    rhs: Box::new(name_expr(offset, span)),
                },
                span,
            });
        }
        let mut value = terms.pop().expect("a read falls on at least one piece");
        for (reading, term) in readings.iter().zip(terms).rev() {
            let guard = Expr {
                kind: ExprKind::Chain {
                    first: Box::new(name_expr("@arg0".to_owned(), span)),
                    links: vec![(CmpOp::Le, self.bound(&reading.span.1, span))],
                },
                span,
            };
            value = Expr {
                kind: ExprKind::If {
                    guard: Box::new(guard),
                    yes: Box::new(term),
                    no: Box::new(value),
                },
                span,
            };
        }
        for (i, arg) in args.iter().enumerate().rev() {
            value = let_in(local(format!("@arg{i}")), arg.value.clone(), value);
        }
        Ok((value, offsets))
    }

    /// The offset bounding one read on one piece; equal reads share it.
    fn offset(
        &mut self,
        key: Option<ReadKey<'a>>,
        state: &str,
        label: &str,
        reading: &Reading<'_>,
        span: Span,
    ) -> usize {
        let next = self.offsets.len();
        let k = key.map_or(next, |key| *self.keys.entry(key).or_insert(next));
        if k == next {
            self.reads.push(format!(
                "{label} within {}",
                plumb_syntax::parser::expr_text(reading.error, 0)
            ));
            let suffix = if k == 0 {
                String::new()
            } else {
                format!("_{k}")
            };
            let bound = self.bound(&reading.bound, span);
            self.offsets.push((
                Ident {
                    text: format!("@{state}_error{suffix}"),
                    span,
                },
                bound,
            ));
        }
        k
    }

    fn caller(&self, binders: &Binders) -> Scope<'a> {
        let mut scope = Scope {
            parameters: self.expand.parameter_bindings.clone(),
            ..Scope::default()
        };
        for (index, (binder, range)) in binders.iter().enumerate() {
            let symbol = format!("@read:{binder}@{index}");
            match range {
                Some((lo, hi)) if lo <= hi => bind(&mut scope, binder, &symbol, lo, hi),
                _ => {
                    scope.rows.remove(binder);
                    scope
                        .locals
                        .insert(binder.clone(), Scalar::Variable(symbol));
                }
            }
        }
        scope
    }

    /// An outward enclosure of the read's time over the boxes of the claim's `forall` variables.
    fn time(&self, name: &str, time: &Expr, scope: &Scope<'a>) -> Lowering<(Scalar, (Q, Q))> {
        self.expand
            .scalar(time, scope)
            .and_then(|value| {
                let at = value.interval(&scope.intervals)?;
                Some((value, (at.lo, at.hi)))
            })
            .ok_or_else(|| {
                Box::new(self.expand.limit().unwrap_or_else(|| {
                    blocked(
                        RefusalReason::Unsupported,
                        &format!(
                            "the time `{name}` is read at has no enclosure; build it from exact constants and `forall` variables of the claim with exact boxes"
                        ),
                    )
                }))
            })
    }

    /// A parameter is a constant or a `forall` variable of the claim, inside the premise's box.
    fn parameter(
        &self,
        name: &str,
        var: &Ident,
        domain: &Domain,
        arg: &Expr,
        caller: &Scope<'a>,
        premise: &Scope<'a>,
    ) -> Lowering<(Scalar, (Q, Q))> {
        let input = self.expand.scalar(arg, caller).and_then(|value| {
            let range = match (&arg.kind, &value) {
                (ExprKind::Name(path), Scalar::Variable(symbol))
                    if !path.declaration && path.segments.len() == 1 =>
                {
                    caller.intervals.get(symbol)?.clone()
                }
                _ => Interval::point(value.exact()?),
            };
            Some((value, range))
        });
        let Some((value, Interval { lo, hi })) = input else {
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
        let (Some(plo), Some(phi)) = (self.exact(plo, premise), self.exact(phi, premise)) else {
            return Err(Box::new(blocked(
                RefusalReason::Unsupported,
                &format!("the certified box of `{}` is not exact", var.text),
            )));
        };
        let above = if *lo_closed { lo >= plo } else { lo > plo };
        let below = if *hi_closed { hi <= phi } else { hi < phi };
        if above && below {
            let key = if lo == hi { Scalar::Number(lo) } else { value };
            return Ok((key, (plo, phi)));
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

    /// The pieces a read at times in `at` falls on, in order. They must tile `at` without gaps.
    fn pieces<'o>(
        &self,
        ode: &'o Ode,
        state: &str,
        (lo, hi): &(Q, Q),
        name: &str,
        premise: &Scope<'a>,
    ) -> Lowering<Vec<Reading<'o>>> {
        let exact = |expr| self.exact(expr, premise);
        let inexact = || {
            Box::new(blocked(
                RefusalReason::Unsupported,
                &format!("the certified interval and pieces of `{name}` must have exact ends"),
            ))
        };
        let outside =
            |detail: String| Err(Box::new(blocked(RefusalReason::DomainViolation, &detail)));
        let times = if lo == hi {
            show(lo)
        } else {
            format!("times in [{}, {}]", show(lo), show(hi))
        };
        let Domain::Interval {
            lo: start,
            lo_closed,
            hi: end,
            hi_closed,
        } = &ode.domain
        else {
            return Err(inexact());
        };
        let whole = exact(start).zip(exact(end)).ok_or_else(inexact)?;
        let above = if *lo_closed {
            *lo >= whole.0
        } else {
            *lo > whole.0
        };
        let below = if *hi_closed {
            *hi <= whole.1
        } else {
            *hi < whole.1
        };
        if !(above && below) {
            return outside(format!(
                "`{name}` is read at {times}, outside the certified interval {}{}, {}{}",
                if *lo_closed { "[" } else { "(" },
                show(&whole.0),
                show(&whole.1),
                if *hi_closed { "]" } else { ")" },
            ));
        }
        let mut readings: Vec<Reading<'o>> = Vec::new();
        for (index, piece) in ode.pieces.iter().enumerate() {
            let span = match &piece.on {
                Some(on) => exact(&on.lo).zip(exact(&on.hi)).ok_or_else(inexact)?,
                None => whole.clone(),
            };
            if span.1 < *lo {
                continue;
            }
            let from = readings.last().map_or(lo, |previous| &previous.span.1);
            if span.0 > *from {
                return outside(format!(
                    "`{name}` is read at {times}, but no piece of its certificate covers ({}, {})",
                    show(from),
                    show(&span.0)
                ));
            }
            let Some(surrogate) = piece.surrogates.iter().find(|s| s.state.text == state) else {
                return Err(inexact());
            };
            let Some(bounds) = Ode::bounds(piece, surrogate) else {
                return Err(inexact());
            };
            let Some(bound) = exact(&bounds.error).filter(|error| !error.is_negative()) else {
                return Err(Box::new(blocked(
                    RefusalReason::Unsupported,
                    &format!("the error bound of `{name}` must be a nonnegative exact number"),
                )));
            };
            let last = *hi <= span.1;
            readings.push(Reading {
                piece: index,
                span,
                surrogate: &surrogate.value,
                error: &bounds.error,
                bound,
            });
            if last {
                return Ok(readings);
            }
        }
        let from = readings.last().map_or(lo, |previous| &previous.span.1);
        outside(format!(
            "`{name}` is read at {times}, but no piece of its certificate covers ({}, {}]",
            show(from),
            show(hi)
        ))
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
