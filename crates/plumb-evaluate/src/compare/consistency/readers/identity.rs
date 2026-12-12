use super::*;
use crate::claims::{Function, derivative::bridge_parameters};

impl Row<'_> {
    pub(super) fn bridge_dependencies(
        &self,
        plan: &Plan<'_>,
        body: &Expr,
        fallback: &BTreeSet<plumb_syntax::span::Span>,
        inputs: &SymbolicInputs,
        check_domain: Option<&Slice>,
    ) -> Option<BTreeSet<String>> {
        let Owner::Bridge(bridge) = self.ev.owner? else {
            return None;
        };
        if check_domain.is_none()
            && !body.any_subexpression(&|e| match &e.kind {
                ExprKind::Fold { .. } => true,
                ExprKind::Call { callee, .. } => callee.role_ref().is_some(),
                _ => false,
            })
        {
            return None;
        }
        // The calculus expander follows siblings. An overridden producer can
        // give the same call a different meaning on the selected instance.
        let role = self.row.role.as_ref()?;
        if !plan
            .closure_producers(std::slice::from_ref(role))
            .iter()
            .all(|p| matches!(p.owner, Owner::Bridge(owner) if std::ptr::eq(owner, bridge)))
        {
            return None;
        }
        bridge_parameters(
            &self.ev.cx.program.resolved,
            self.theory,
            bridge,
            body,
            self.locals(fallback),
            &inputs.ranges,
            |term| {
                if let Some(slice) = check_domain {
                    if !slice.defined(term, self, inputs) {
                        *term = Scalar::Unsupported;
                    }
                } else {
                    rename_binders(term, &mut Vec::new());
                }
            },
        )
    }
}

// Compare bound variables by lexical depth. Bounds still belong to the
// enclosing scope and free parameters keep their original identities.
fn rename_binders(term: &mut Scalar, stack: &mut Vec<String>) {
    let symbol = |depth| format!("@reader:{depth}");
    match term {
        Scalar::Variable(name) => {
            if let Some(depth) = stack.iter().rposition(|id| id == name) {
                *name = symbol(depth);
            }
        }
        Scalar::Integral {
            variable,
            lo,
            hi,
            body,
        } => {
            rename_binders(Rc::make_mut(lo), stack);
            rename_binders(Rc::make_mut(hi), stack);
            stack.push(std::mem::replace(variable, symbol(stack.len())));
            rename_binders(Rc::make_mut(body), stack);
            stack.pop();
        }
        Scalar::Call(Function::Root(variable), args) => {
            let [lo, hi, body] = args.as_mut_slice() else {
                return;
            };
            rename_binders(lo, stack);
            rename_binders(hi, stack);
            stack.push(std::mem::replace(variable, symbol(stack.len())));
            rename_binders(body, stack);
            stack.pop();
        }
        Scalar::Sum(a, b)
        | Scalar::Difference(a, b)
        | Scalar::Product(a, b)
        | Scalar::Quotient(a, b)
        | Scalar::Power(a, b) => {
            rename_binders(Rc::make_mut(a), stack);
            rename_binders(Rc::make_mut(b), stack);
        }
        Scalar::Call(_, args) => {
            for arg in args {
                rename_binders(arg, stack);
            }
        }
        Scalar::Number(_) | Scalar::Unsupported => {}
    }
}
