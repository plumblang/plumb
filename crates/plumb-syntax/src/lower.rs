use crate::ast::{
    Arg, Axis, BinOp, CmpOp, Decimal, Def, Expr, ExprKind, Ident, Member, Param, Path, UnOp,
};
use crate::diag::{Code, Diagnostic};
use crate::span::{Span, Spanned};

/// Backend quantities whose second-to-last argument is a multipole.
pub const SPECTRUM_BACKENDS: [&str; 4] = [
    "camb.lensed_tt",
    "camb.lensed_ee",
    "camb.lensed_te",
    "camb.lens_potential_pp",
];
/// The multipoles a spectrum backend reports.
pub const MULTIPOLES: std::ops::RangeInclusive<i64> = 2..=9000;

/// The parameter holding one multipole of a range binding.
pub fn slot_name(binding: &str, multipole: i64) -> String {
    format!("{binding}[{multipole}]")
}

/// The binding a backend parameter was declared as: `tt` for the slot `tt[576]`.
pub fn declared_binding(name: &str) -> &str {
    name.split_once('[').map_or(name, |(binding, _)| binding)
}

/// Replaces each `param x(l in range(lo, hi)) : T from f(..., l, d)` with one slot parameter per
/// multipole, the slot vector `x[]` and `def x(l): T when lo <= l < hi = x[][l - lo]`.
pub fn backend_ranges(members: &mut Vec<Spanned<Member>>, diagnostics: &mut Vec<Diagnostic>) {
    if !members
        .iter()
        .any(|m| matches!(&m.node, Member::Param { param: p, .. } if p.axis.is_some()))
    {
        return;
    }
    for member in std::mem::take(members) {
        let Member::Param {
            param: param @ Param {
                axis: Some(axis), ..
            },
            is_override,
        } = &member.node
        else {
            members.push(member);
            continue;
        };
        match lower(param, axis, *is_override) {
            Ok(lowered) => members.extend(lowered.into_iter().map(|node| Spanned {
                node,
                span: member.span,
            })),
            Err(diagnostic) => {
                diagnostics.push(*diagnostic);
                members.push(Spanned {
                    node: Member::Def {
                        is_override: *is_override,
                        def: Def {
                            fixed: None,
                            name: param.name.clone(),
                            params: vec![multipole(&axis.var)],
                            ty: Some(param.ty.clone()),
                            guard: None,
                            body: Expr {
                                kind: ExprKind::Error,
                                span: axis.range.span,
                            },
                        },
                    },
                    span: member.span,
                });
            }
        }
    }
}

fn refuse(span: Span, message: String, help: &str) -> Box<Diagnostic> {
    Box::new(Diagnostic::syntax_error(
        Code::InvalidBackendRange,
        span,
        message,
        help,
    ))
}

fn multipole(var: &Ident) -> Param {
    Param {
        name: var.clone(),
        ty: crate::ast::Type::Named {
            name: Ident {
                text: "Dimensionless".into(),
                span: var.span,
            },
            args: Vec::new(),
            span: var.span,
        },
        axis: None,
        backend: None,
        bounds: None,
    }
}

fn not_a_range(axis: &Axis) -> Box<Diagnostic> {
    refuse(
        axis.range.span,
        "a multipole binder ranges over `range(lo, hi)`".into(),
        "write `l in range(lo, hi)` for the multipoles lo through hi - 1",
    )
}

fn lower(param: &Param, axis: &Axis, is_override: bool) -> Result<Vec<Member>, Box<Diagnostic>> {
    let name = &param.name;
    let var = &axis.var;
    let call = param.backend.as_deref().expect("parser requires `from`");
    let ExprKind::Call { callee, args } = &call.kind else {
        return Err(refuse(
            call.span,
            format!(
                "`{}` binds a multipole range without a backend call",
                name.text
            ),
            "write `from camb.lensed_tt(<cosmology>, l, <discrepancy>)`",
        ));
    };
    let backend = callee.dotted();
    if !SPECTRUM_BACKENDS.contains(&backend.as_str()) {
        return Err(refuse(
            callee.span,
            format!("`{backend}` has no multipole axis"),
            "bind a multipole range only from camb.lensed_tt, camb.lensed_ee, camb.lensed_te or camb.lens_potential_pp",
        ));
    }
    let is_var = |arg: &Arg| {
        arg.name.is_none()
            && matches!(&arg.value.kind, ExprKind::Name(p) if !p.declaration
                && matches!(p.segments.as_slice(), [id] if id.text == var.text))
    };
    let axis_slot = args.len().checked_sub(2).filter(|&i| is_var(&args[i]));
    if let Some(misplaced) = args
        .iter()
        .enumerate()
        .find(|(i, arg)| Some(*i) != axis_slot && arg.value.reads(&var.text))
    {
        return Err(refuse(
            misplaced.1.value.span,
            format!("`{}` may appear only as the multipole argument", var.text),
            "pass the multipole binder once, as the argument before the discrepancy",
        ));
    }
    let Some(axis_slot) = axis_slot else {
        return Err(refuse(
            call.span,
            format!("`{backend}` does not read the multipole `{}`", var.text),
            "pass the multipole binder as the argument before the discrepancy",
        ));
    };
    let ExprKind::Call {
        callee: range,
        args: bounds,
    } = &axis.range.kind
    else {
        return Err(not_a_range(axis));
    };
    if range.dotted() != "range" {
        return Err(not_a_range(axis));
    }
    let [lo, hi] = bounds.as_slice() else {
        return Err(refuse(
            axis.range.span,
            "a multipole range takes two bounds".into(),
            "write `range(lo, hi)` for the multipoles lo through hi - 1",
        ));
    };
    let bound = |arg: &Arg| {
        integer(&arg.value)
            .filter(|_| arg.name.is_none())
            .ok_or_else(|| {
                refuse(
                    arg.value.span,
                    "a multipole bound must be an integer literal".into(),
                    "write the first multipole and one past the last as integers",
                )
            })
    };
    let (first, end) = (bound(lo)?, bound(hi)?);
    if end <= first {
        return Err(refuse(
            axis.range.span,
            format!("`range({first}, {end})` contains no multipole"),
            "write `range(lo, hi)` with lo below hi; hi itself is excluded",
        ));
    }
    let (start, last) = (
        i128::from(*MULTIPOLES.start()),
        i128::from(*MULTIPOLES.end()),
    );
    let outside = if first < start || first > last {
        Some(&lo.value)
    } else if end > last + 1 {
        Some(&hi.value)
    } else {
        None
    };
    if let Some(bound) = outside {
        return Err(refuse(
            bound.span,
            format!(
                "`range({first}, {end})` reaches outside the multipoles {start} to {last} that `{backend}` reports"
            ),
            "bound the range by range(2, 9001) at most",
        ));
    }
    let (first, end) = (first as i64, end as i64);

    let number = |value: i64, span: Span| Expr {
        kind: ExprKind::Number(crate::parser::decimal(&value.to_string()).expect("integer")),
        span,
    };
    let local = || Expr {
        kind: ExprKind::Name(Path::named(&var.text, var.span)),
        span: var.span,
    };
    let vector = format!("{}[]", name.text);
    let mut lowered: Vec<_> = (first..end)
        .map(|multipole| {
            let mut call = call.clone();
            if let ExprKind::Call { args, .. } = &mut call.kind {
                let span = args[axis_slot].value.span;
                args[axis_slot].value = number(multipole, span);
            }
            Member::Param {
                is_override: false,
                param: Param {
                    name: Ident {
                        text: slot_name(&name.text, multipole),
                        span: name.span,
                    },
                    ty: param.ty.clone(),
                    axis: None,
                    backend: Some(Box::new(call)),
                    bounds: None,
                },
            }
        })
        .collect();
    lowered.push(Member::Def {
        is_override: false,
        def: Def {
            fixed: None,
            name: Ident {
                text: vector.clone(),
                span: name.span,
            },
            params: Vec::new(),
            ty: None,
            guard: None,
            body: Expr {
                kind: ExprKind::Array(
                    (first..end)
                        .map(|multipole| Expr {
                            kind: ExprKind::Name(Path::named(
                                &slot_name(&name.text, multipole),
                                name.span,
                            )),
                            span: name.span,
                        })
                        .collect(),
                ),
                span: name.span,
            },
        },
    });
    lowered.push(Member::Def {
        is_override,
        def: Def {
            fixed: None,
            name: name.clone(),
            params: vec![multipole(var)],
            ty: Some(param.ty.clone()),
            guard: Some(Expr {
                kind: ExprKind::Chain {
                    first: Box::new(number(first, lo.value.span)),
                    links: vec![
                        (CmpOp::Le, local()),
                        (CmpOp::Lt, number(end, hi.value.span)),
                    ],
                },
                span: axis.range.span,
            }),
            body: Expr {
                kind: ExprKind::Subscript {
                    base: Box::new(Expr {
                        kind: ExprKind::Name(Path::named(&vector, name.span)),
                        span: name.span,
                    }),
                    index: Box::new(Expr {
                        kind: ExprKind::Binary {
                            op: BinOp::Sub,
                            lhs: Box::new(local()),
                            rhs: Box::new(number(first, lo.value.span)),
                        },
                        span: var.span,
                    }),
                },
                span: axis.range.span,
            },
        },
    });
    Ok(lowered)
}

pub(crate) fn integer(expr: &Expr) -> Option<i128> {
    match &expr.kind {
        ExprKind::Number(Decimal { digits, exp10, .. }) if *exp10 >= 0 => digits
            .parse::<i128>()
            .ok()?
            .checked_mul(10i128.checked_pow(exp10.unsigned_abs())?),
        ExprKind::Unary {
            op: UnOp::Neg,
            operand,
        } => integer(operand)?.checked_neg(),
        _ => None,
    }
}
