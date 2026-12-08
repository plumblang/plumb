use std::collections::BTreeMap;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};
use plumb_domain::units::{BASE_UNITS, KNOWN_UNITS, lookup_unit};

use crate::ast::{BinOp, Decimal, Expr, ExprKind, Ident, ItemKind, Module, StrLit, Type, UnOp};
use crate::diag::{Code, Diagnostic, Label};
use crate::elab::dim_text;
use crate::ir::{Dim, DimRatVec, ResolvedUnit};
use crate::span::Span;

const MAX_EXP10: u32 = 1000;
const MAX_POWER: i32 = 64;

pub(super) fn misplaced(module: &Module) -> impl Iterator<Item = Diagnostic> + '_ {
    module.items.iter().filter_map(|item| match &item.kind {
        ItemKind::Unit { symbol, .. } => Some(Diagnostic::syntax_error(
            Code::InvalidUnitDeclaration,
            symbol.span,
            "unit declarations are only allowed in std.core",
            "use the built-in units, or declare a `convention` for a model-specific reference scale",
        )),
        _ => None,
    })
}

/// Evaluates every `unit` declaration of `std.core` to its exact scale `q * pi^k` in Plumb's coherent
/// units, and checks it against the closed symbol table: one declaration per symbol, matching dimension,
/// and bare declarations exactly for the base units.
pub(super) fn unit_table(core: &Module) -> (BTreeMap<String, ResolvedUnit>, Vec<Diagnostic>) {
    let mut table = Table {
        decls: BTreeMap::new(),
        conventions: BTreeMap::new(),
        done: BTreeMap::new(),
        stack: Vec::new(),
        diagnostics: Vec::new(),
    };
    for item in &core.items {
        match &item.kind {
            ItemKind::Unit {
                symbol,
                scale,
                authority,
            } => table.declare(symbol, scale.as_ref(), authority),
            ItemKind::Convention {
                name, ty, value, ..
            } => {
                table.conventions.insert(name.text.as_str(), (ty, value));
            }
            _ => {}
        }
    }
    let anchor = core
        .items
        .iter()
        .find(|item| matches!(item.kind, ItemKind::Unit { .. }))
        .or(core.items.first())
        .map(|item| item.span)
        .or(core.comments.first().copied())
        .unwrap_or(Span::new(crate::span::FileId(0), 0, 0));
    let missing: Vec<String> = KNOWN_UNITS
        .iter()
        .map(|def| def.symbol)
        .filter(|symbol| *symbol != "1" && !table.decls.contains_key(symbol))
        .map(|symbol| format!("`{symbol}`"))
        .collect();
    if !missing.is_empty() {
        table.diagnostics.push(Diagnostic::syntax_error(
            Code::InvalidUnitDeclaration,
            anchor,
            format!(
                "std.core declares no scale for built-in unit{} {}",
                if missing.len() == 1 { "" } else { "s" },
                missing.join(", ")
            ),
            "declare each as `unit <symbol> = <scale> \"<authority>\"`, or `unit <symbol> \"<authority>\"` for a base unit",
        ));
    }
    let symbols: Vec<&str> = table.decls.keys().copied().collect();
    let mut units = BTreeMap::new();
    for symbol in symbols {
        if let Some(Ok(scale)) = table.unit(symbol) {
            let decl = &table.decls[symbol];
            units.insert(
                symbol.to_owned(),
                ResolvedUnit {
                    symbol: symbol.to_owned(),
                    scale: decl.scale.cloned(),
                    authority: decl.authority.value.clone(),
                    exact: scale.q,
                    pi_pow: scale.pi,
                    span: decl.symbol.span,
                },
            );
        }
    }
    (units, table.diagnostics)
}

#[derive(Clone)]
struct Scale {
    q: BigRational,
    pi: i32,
}

impl Scale {
    fn rational(q: BigRational) -> Self {
        Self { q, pi: 0 }
    }

    fn mul(&self, o: &Self) -> Option<Self> {
        Some(Self {
            q: &self.q * &o.q,
            pi: self.pi.checked_add(o.pi)?,
        })
    }

    fn pow(&self, n: i32) -> Option<Self> {
        if self.q.is_zero() && n < 0 {
            return None;
        }
        let q = if n >= 0 {
            num_traits::pow(self.q.clone(), n.unsigned_abs() as usize)
        } else {
            num_traits::pow(self.q.recip(), n.unsigned_abs() as usize)
        };
        Some(Self {
            q,
            pi: self.pi.checked_mul(n)?,
        })
    }
}

struct Decl<'m> {
    symbol: &'m Ident,
    scale: Option<&'m Expr>,
    authority: &'m StrLit,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Node<'m> {
    Unit(&'m str),
    Convention(&'m str),
}

enum Fail {
    NotExact(Span),
    Reported,
}

type Eval = Result<(Scale, DimRatVec), Fail>;

struct Table<'m> {
    decls: BTreeMap<&'m str, Decl<'m>>,
    conventions: BTreeMap<&'m str, (&'m Type, &'m Expr)>,
    done: BTreeMap<Node<'m>, Option<(Scale, DimRatVec)>>,
    stack: Vec<Node<'m>>,
    diagnostics: Vec<Diagnostic>,
}

impl<'m> Table<'m> {
    fn declare(&mut self, symbol: &'m Ident, scale: Option<&'m Expr>, authority: &'m StrLit) {
        let name = symbol.text.as_str();
        if lookup_unit(name).is_none_or(|def| def.symbol == "1") {
            self.diagnostics.push(
                Diagnostic::syntax_error(
                    Code::UnknownUnit,
                    symbol.span,
                    format!("unknown unit `{name}`"),
                    "declare only symbols of Plumb's closed unit table",
                )
                .with_suggestion(
                    name,
                    KNOWN_UNITS
                        .iter()
                        .map(|def| def.symbol)
                        .filter(|s| *s != "1"),
                ),
            );
            return;
        }
        if let Some(first) = self.decls.get(name) {
            let mut diagnostic = Diagnostic::syntax_error(
                Code::DuplicateDefinition,
                symbol.span,
                format!("duplicate unit declaration for `{name}`"),
                "declare each unit once",
            );
            diagnostic.secondary.push(Label {
                span: first.symbol.span,
                text: "first declared here".into(),
            });
            self.diagnostics.push(diagnostic);
            return;
        }
        let base = BASE_UNITS.contains(&name);
        if base != scale.is_none() {
            let (message, help) = if base {
                (
                    format!("base unit `{name}` takes no scale"),
                    "a base unit is the coherent unit of its dimension; drop the `= <scale>`",
                )
            } else {
                (
                    format!("unit `{name}` is not a base unit"),
                    "give it an explicit `= <scale>` in terms of other units and std.core conventions",
                )
            };
            self.diagnostics.push(Diagnostic::syntax_error(
                Code::InvalidUnitDeclaration,
                symbol.span,
                message,
                help,
            ));
            return;
        }
        self.decls.insert(
            name,
            Decl {
                symbol,
                scale,
                authority,
            },
        );
    }

    /// The declared unit's scale, or `None` for a symbol without a valid declaration (already reported).
    fn unit(&mut self, symbol: &'m str) -> Option<Result<Scale, Fail>> {
        if symbol == "1" {
            return Some(Ok(Scale::rational(BigRational::one())));
        }
        let decl = self.decls.get(symbol)?;
        let (span, scale) = (decl.symbol.span, decl.scale);
        let Some(scale) = scale else {
            return Some(Ok(Scale::rational(BigRational::one())));
        };
        let expected = DimRatVec::from_unit_symbol(symbol).expect("declared units are known");
        Some(
            self.node(Node::Unit(symbol), span, scale, |table, (value, dim)| {
                if *dim != expected {
                    table.diagnostics.push(Diagnostic::syntax_error(
                        Code::DimensionMismatch,
                        scale.span,
                        format!(
                            "unit `{symbol}` has dimension {}, but its declaration has dimension {}",
                            dim_text(&Dim::from_vec(expected)),
                            dim_text(&Dim::from_vec(*dim)),
                        ),
                        "write the scale as a quantity of the same dimension as the unit",
                    ));
                    return false;
                }
                if !value.q.is_positive() {
                    table.not_exact(Node::Unit(symbol), scale.span);
                    return false;
                }
                true
            })
            .map(|(value, _)| value),
        )
    }

    fn not_exact(&mut self, node: Node<'_>, span: Span) {
        let message = match node {
            Node::Unit(symbol) => format!(
                "unit `{symbol}` scale must be a positive exact rational times an integer power of `pi`"
            ),
            Node::Convention(name) => format!(
                "convention `{name}` used in a unit scale must be an exact rational times an integer power of `pi`"
            ),
        };
        self.diagnostics.push(Diagnostic::syntax_error(
            Code::InvalidUnitDeclaration,
            span,
            message,
            "build the scale from decimal literals, `pi`, quantities of declared units and std.core conventions with `*`, `/` and integer `^`",
        ));
    }

    fn node(
        &mut self,
        node: Node<'m>,
        span: Span,
        expr: &'m Expr,
        accept: impl FnOnce(&mut Self, &(Scale, DimRatVec)) -> bool,
    ) -> Eval {
        if let Some(done) = self.done.get(&node) {
            return done.clone().ok_or(Fail::Reported);
        }
        if let Some(at) = self.stack.iter().position(|n| *n == node) {
            let names: Vec<String> = self.stack[at..]
                .iter()
                .chain([&node])
                .map(|n| match n {
                    Node::Unit(s) | Node::Convention(s) => format!("`{s}`"),
                })
                .collect();
            self.diagnostics.push(Diagnostic::syntax_error(
                Code::DependencyCycle,
                span,
                format!("cyclic unit definition: {}", names.join(" -> ")),
                Code::DependencyCycle.explanation(),
            ));
            return Err(Fail::Reported);
        }
        self.stack.push(node);
        let result = self.eval(expr);
        self.stack.pop();
        let result = match result {
            Ok(value) if accept(self, &value) => Some(value),
            Ok(_) | Err(Fail::Reported) => None,
            Err(Fail::NotExact(at)) => {
                self.not_exact(node, at);
                None
            }
        };
        self.done.insert(node, result.clone());
        result.ok_or(Fail::Reported)
    }

    fn eval(&mut self, expr: &'m Expr) -> Eval {
        let not_exact = || Fail::NotExact(expr.span);
        match &expr.kind {
            ExprKind::Number(value) => Ok((
                Scale::rational(decimal(value).ok_or_else(not_exact)?),
                DimRatVec::ZERO,
            )),
            ExprKind::Quantity { value, unit } => {
                let mut acc = Scale::rational(decimal(value).ok_or_else(not_exact)?);
                for (ident, exp) in &unit.factors {
                    let factor = match self.unit(ident.text.as_str()) {
                        Some(factor) => factor?,
                        None => return Err(Fail::Reported),
                    };
                    acc = acc
                        .mul(&factor.pow(i32::from(*exp)).ok_or_else(not_exact)?)
                        .ok_or_else(not_exact)?;
                }
                Ok((acc, DimRatVec::from_unit_expr(unit).ok_or_else(not_exact)?))
            }
            ExprKind::Name(path) if path.segments.len() == 1 => {
                let name = path.segments[0].text.as_str();
                if name == "pi" {
                    return Ok((
                        Scale {
                            q: BigRational::one(),
                            pi: 1,
                        },
                        DimRatVec::ZERO,
                    ));
                }
                let &(ty, value) = self.conventions.get(name).ok_or_else(not_exact)?;
                let declared = type_dim(ty).ok_or_else(not_exact)?;
                let (scale, _) =
                    self.node(Node::Convention(name), path.span, value, |_, _| true)?;
                Ok((scale, declared))
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                operand,
            } => {
                let (scale, dim) = self.eval(operand)?;
                Ok((
                    Scale {
                        q: -scale.q,
                        pi: scale.pi,
                    },
                    dim,
                ))
            }
            ExprKind::Binary { op, lhs, rhs } => {
                let (l, ld) = self.eval(lhs)?;
                match op {
                    BinOp::Mul | BinOp::Div => {
                        let (r, rd) = self.eval(rhs)?;
                        let (r, rd) = if *op == BinOp::Div {
                            if r.q.is_zero() {
                                return Err(not_exact());
                            }
                            (r.pow(-1).ok_or_else(not_exact)?, rd.checked_scale(frac(-1)))
                        } else {
                            (r, Some(rd))
                        };
                        Ok((
                            l.mul(&r).ok_or_else(not_exact)?,
                            ld.checked_add(rd.ok_or_else(not_exact)?)
                                .ok_or_else(not_exact)?,
                        ))
                    }
                    BinOp::Pow => {
                        let (r, rd) = self.eval(rhs)?;
                        let n = (r.pi == 0 && rd.is_zero() && r.q.is_integer())
                            .then(|| r.q.to_integer().to_i32())
                            .flatten()
                            .filter(|n| n.abs() <= MAX_POWER)
                            .ok_or_else(not_exact)?;
                        Ok((
                            l.pow(n).ok_or_else(not_exact)?,
                            ld.checked_scale(frac(n)).ok_or_else(not_exact)?,
                        ))
                    }
                    _ => Err(not_exact()),
                }
            }
            _ => Err(not_exact()),
        }
    }
}

fn frac(n: i32) -> crate::ir::Frac {
    crate::ir::Frac::from_int(n)
}

fn type_dim(ty: &Type) -> Option<DimRatVec> {
    match ty {
        Type::Unit(unit) => DimRatVec::from_unit_expr(unit),
        Type::Named { name, args, .. } if name.text == "Dimensionless" && args.is_empty() => {
            Some(DimRatVec::ZERO)
        }
        Type::Named { .. } => None,
    }
}

fn decimal(value: &Decimal) -> Option<BigRational> {
    if value.exp10.unsigned_abs() > MAX_EXP10 {
        return None;
    }
    let digits = BigInt::parse_bytes(value.digits.as_bytes(), 10)?;
    let scale = num_traits::pow(BigInt::from(10u8), value.exp10.unsigned_abs() as usize);
    Some(if value.exp10 >= 0 {
        BigRational::from_integer(digits * scale)
    } else {
        BigRational::new(digits, scale)
    })
}
