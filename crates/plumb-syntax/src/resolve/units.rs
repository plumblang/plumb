use std::collections::BTreeMap;

use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::{One, Signed, ToPrimitive, Zero};

use crate::ast::{
    BinOp, Decimal, Expr, ExprKind, Ident, ItemKind, Module, StrLit, Type, UnOp, UnitExpr,
    UnitSignature,
};
use crate::diag::{Code, Diagnostic, Label};
use crate::elab::dim_text;
use crate::ir::{BASE_UNITS, Dim, DimRatVec, ResolvedUnit, Units};
use crate::span::Span;

const MAX_EXP10: u32 = 1000;
const MAX_POWER: u32 = 64;
// Repeated powers through otherwise small declarations can grow exponentially.
const MAX_SCALE_BITS: u64 = 1 << 20;

pub(super) fn misplaced(module: &Module) -> impl Iterator<Item = Diagnostic> + '_ {
    module.items.iter().filter_map(|item| match &item.kind {
        ItemKind::Unit { symbol, .. } => Some(Diagnostic::syntax_error(
            Code::InvalidUnitDeclaration,
            symbol.span,
            "unit declarations are only allowed in std.core",
            "use units from the standard library, or declare a `convention` for a model-specific reference scale",
        )),
        _ => None,
    })
}

fn base(symbol: &str) -> Option<(&'static str, DimRatVec)> {
    BASE_UNITS
        .iter()
        .find(|u| u.0 == symbol)
        .map(|u| (u.1, u.2))
}

fn coherent(unit: &UnitExpr) -> Option<DimRatVec> {
    DimRatVec::from_factors(unit, |name| match name {
        "1" => Some(DimRatVec::ZERO),
        _ => Some(base(name)?.1),
    })
}

/// An alternate standard library may add symbols but cannot drop or retype a shipped one.
fn required() -> &'static BTreeMap<&'static str, DimRatVec> {
    static REQUIRED: std::sync::OnceLock<BTreeMap<&str, DimRatVec>> = std::sync::OnceLock::new();
    REQUIRED.get_or_init(|| {
        let mut dimensions: BTreeMap<_, _> = BASE_UNITS.iter().map(|u| (u.0, u.2)).collect();
        for item in &super::embedded_prelude().items {
            if let ItemKind::Unit {
                symbol,
                signature: Some(signature),
                ..
            } = &item.kind
                && let Some(dim) = coherent(&signature.dimension)
            {
                dimensions.entry(symbol.text.as_str()).or_insert(dim);
            }
        }
        dimensions
    })
}

/// Collect every signature before evaluating any scale, including through conventions.
pub(super) fn unit_table(core: &Module) -> (Units, Vec<Diagnostic>) {
    let mut table = Table {
        decls: BTreeMap::new(),
        conventions: BTreeMap::new(),
        done: BTreeMap::new(),
        diagnostics: Vec::new(),
    };
    for item in &core.items {
        match &item.kind {
            ItemKind::Unit {
                symbol,
                signature,
                scale,
                authority,
            } => table.declare(symbol, signature.as_ref(), scale.as_ref(), authority),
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
    let missing: Vec<String> = required()
        .keys()
        .filter(|symbol| !table.decls.contains_key(**symbol))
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
            "declare each as `unit <symbol> \"<name>\": <coherent units> = <scale> \"<authority>\"`, or `unit <symbol> \"<authority>\"` for a base unit",
        ));
    }
    let symbols: Vec<&str> = table.decls.keys().copied().collect();
    let mut units = BTreeMap::new();
    for symbol in symbols {
        if let Some(scale) = table.unit(symbol) {
            let decl = &table.decls[symbol];
            units.insert(
                symbol.to_owned(),
                ResolvedUnit {
                    symbol: symbol.to_owned(),
                    name: decl.name.to_owned(),
                    dimension: decl.dimension,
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

    fn bits(q: &BigRational) -> u64 {
        q.numer().bits().max(q.denom().bits())
    }

    fn bounded(q: BigRational, pi: i32) -> Option<Self> {
        (Self::bits(&q) <= MAX_SCALE_BITS).then_some(Self { q, pi })
    }

    fn mul(&self, o: &Self) -> Option<Self> {
        Self::bounded(&self.q * &o.q, self.pi.checked_add(o.pi)?)
    }

    fn pow(&self, n: i32) -> Option<Self> {
        let minimum_bits = (Self::bits(&self.q) - 1) * u64::from(n.unsigned_abs());
        if (self.q.is_zero() && n < 0) || minimum_bits >= MAX_SCALE_BITS {
            return None;
        }
        let q = if n >= 0 {
            num_traits::pow(self.q.clone(), n.unsigned_abs() as usize)
        } else {
            num_traits::pow(self.q.recip(), n.unsigned_abs() as usize)
        };
        Self::bounded(q, self.pi.checked_mul(n)?)
    }
}

struct Decl<'m> {
    symbol: &'m Ident,
    name: &'m str,
    dimension: DimRatVec,
    scale: Option<&'m Expr>,
    authority: &'m StrLit,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Node<'m> {
    Unit(&'m str),
    Convention(&'m str),
}

enum Fail<'m> {
    Dependency(Node<'m>, Span),
    NotExact(Span),
    Reported,
}

type Eval<'m> = Result<(Scale, DimRatVec), Fail<'m>>;

struct Table<'m> {
    decls: BTreeMap<&'m str, Decl<'m>>,
    conventions: BTreeMap<&'m str, (&'m Type, &'m Expr)>,
    done: BTreeMap<Node<'m>, Option<(Scale, DimRatVec)>>,
    diagnostics: Vec<Diagnostic>,
}

impl<'m> Table<'m> {
    fn declare(
        &mut self,
        symbol: &'m Ident,
        signature: Option<&'m UnitSignature>,
        scale: Option<&'m Expr>,
        authority: &'m StrLit,
    ) {
        let name = symbol.text.as_str();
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
        let invalid = |message: String| {
            Diagnostic::syntax_error(
                Code::InvalidUnitDeclaration,
                symbol.span,
                message,
                "declare a base unit with its authority alone, or write e.g. `unit km \"kilometre\": m = 1e3 m \"SI prefix kilo.\"`",
            )
        };
        let (display, dimension) = if let Some(base) = base(name) {
            if scale.is_some() || signature.is_some() {
                self.diagnostics.push(invalid(format!(
                    "base unit `{name}` takes no scale or signature"
                )));
                return;
            }
            base
        } else {
            let Some(signature) = signature else {
                if !required().contains_key(name) {
                    self.diagnostics.push(
                        Diagnostic::syntax_error(
                            Code::UnknownUnit,
                            symbol.span,
                            format!("unknown unit `{name}`"),
                            "give a derived unit its name and dimension in coherent units",
                        )
                        .with_suggestion(name, required().keys().copied()),
                    );
                } else {
                    self.diagnostics.push(invalid(format!(
                        "derived unit `{name}` needs a name, dimension and scale"
                    )));
                }
                return;
            };
            if scale.is_none() || !crate::parser::valid_unit_symbol(name) {
                self.diagnostics.push(invalid(format!(
                    "invalid derived unit `{name}` or missing scale"
                )));
                return;
            }
            if signature.name.value.trim().is_empty()
                || signature.name.value.chars().any(char::is_control)
            {
                self.diagnostics.push(invalid(format!(
                    "unit `{name}` needs a nonempty single-line name"
                )));
                return;
            }
            let Some(dim) = coherent(&signature.dimension) else {
                self.diagnostics.push(invalid(format!(
                    "write the dimension of `{name}` using only coherent base units"
                )));
                return;
            };
            if let Some(&expected) = required().get(name)
                && dim != expected
            {
                self.diagnostics.push(Diagnostic::syntax_error(
                    Code::DimensionMismatch,
                    signature.dimension.span,
                    format!(
                        "unit `{name}` must have dimension {}",
                        dim_text(&Dim::from_vec(expected))
                    ),
                    "keep the dimension declared by the embedded standard library",
                ));
                return;
            }
            (signature.name.value.as_str(), dim)
        };
        if authority.value.trim().is_empty() {
            self.diagnostics
                .push(invalid(format!("unit `{name}` needs an authority")));
            return;
        }
        self.decls.insert(
            name,
            Decl {
                symbol,
                name: display,
                dimension,
                scale,
                authority,
            },
        );
    }

    // A library can contain arbitrarily long chains. Suspend a scale on its first
    // unresolved dependency, then retry it against the memoized result.
    fn unit(&mut self, symbol: &'m str) -> Option<Scale> {
        let root = Node::Unit(symbol);
        if !self.done.contains_key(&root) {
            let mut pending = vec![root];
            let mut active = BTreeMap::from([(root, 0)]);
            while let Some(&node) = pending.last() {
                let value = match self.definition(node) {
                    Ok(value) => Some(value),
                    Err(Fail::Dependency(next, span)) => {
                        if let Some(&at) = active.get(&next) {
                            let names: Vec<_> = pending[at..]
                                .iter()
                                .chain([&next])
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
                            None
                        } else {
                            active.insert(next, pending.len());
                            pending.push(next);
                            continue;
                        }
                    }
                    Err(Fail::NotExact(at)) => {
                        self.not_exact(node, at);
                        None
                    }
                    Err(Fail::Reported) => None,
                };
                self.done.insert(node, value);
                active.remove(&node);
                pending.pop();
            }
        }
        Some(self.done[&root].as_ref()?.0.clone())
    }

    fn definition(&mut self, node: Node<'m>) -> Eval<'m> {
        let (expr, expected) = match node {
            Node::Unit(symbol) => {
                let decl = &self.decls[symbol];
                let Some(scale) = decl.scale else {
                    return Ok((Scale::rational(BigRational::one()), decl.dimension));
                };
                (scale, decl.dimension)
            }
            Node::Convention(name) => {
                let (ty, value) = self.conventions[name];
                let dim = match ty {
                    Type::Unit(unit) => self.dimension(unit).ok_or(Fail::NotExact(unit.span))?,
                    Type::Named { name, args, .. }
                        if name.text == "Dimensionless" && args.is_empty() =>
                    {
                        DimRatVec::ZERO
                    }
                    Type::Named { .. } => return Err(Fail::NotExact(value.span)),
                };
                (value, dim)
            }
        };
        let (value, dim) = self.eval(expr)?;
        if dim != expected {
            let what = match node {
                Node::Unit(symbol) => format!("unit `{symbol}`"),
                Node::Convention(name) => format!("convention `{name}` used in a unit scale"),
            };
            self.diagnostics.push(Diagnostic::syntax_error(
                Code::DimensionMismatch,
                expr.span,
                format!(
                    "{what} has dimension {}, expected {}",
                    dim_text(&Dim::from_vec(dim)),
                    dim_text(&Dim::from_vec(expected))
                ),
                "write a scale of the declared dimension",
            ));
            return Err(Fail::Reported);
        }
        if matches!(node, Node::Unit(_)) && !value.q.is_positive() {
            return Err(Fail::NotExact(expr.span));
        }
        Ok((value, dim))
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
            "build the scale from decimal literals, `pi`, quantities of declared units and std.core conventions with `*`, `/` and integer `^`. Keep every numerator and denominator within 1,048,576 bits",
        ));
    }

    fn dependency(&self, node: Node<'m>, span: Span) -> Eval<'m> {
        self.done
            .get(&node)
            .ok_or(Fail::Dependency(node, span))?
            .clone()
            .ok_or(Fail::Reported)
    }

    fn dimension(&self, unit: &UnitExpr) -> Option<DimRatVec> {
        DimRatVec::from_factors(unit, |sym| match sym {
            "1" => Some(DimRatVec::ZERO),
            _ => Some(self.decls.get(sym)?.dimension),
        })
    }

    fn eval(&self, expr: &'m Expr) -> Eval<'m> {
        let not_exact = || Fail::NotExact(expr.span);
        match &expr.kind {
            ExprKind::Number(value) => Ok((
                Scale::rational(decimal(value).ok_or_else(not_exact)?),
                DimRatVec::ZERO,
            )),
            ExprKind::Quantity { value, unit } => {
                let mut acc = Scale::rational(decimal(value).ok_or_else(not_exact)?);
                for (ident, exp) in &unit.factors {
                    if ident.text == "1" {
                        continue;
                    }
                    let decl = self.decls.get(ident.text.as_str()).ok_or_else(not_exact)?;
                    let (factor, _) = self.dependency(Node::Unit(&ident.text), decl.symbol.span)?;
                    acc = acc
                        .mul(&factor.pow(i32::from(*exp)).ok_or_else(not_exact)?)
                        .ok_or_else(not_exact)?;
                }
                Ok((acc, self.dimension(unit).ok_or_else(not_exact)?))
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
                if !self.conventions.contains_key(name) {
                    return Err(not_exact());
                }
                self.dependency(Node::Convention(name), path.span)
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
                            .filter(|n| n.unsigned_abs() <= MAX_POWER)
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

fn decimal(value: &Decimal) -> Option<BigRational> {
    if value.exp10.unsigned_abs() > MAX_EXP10 || value.digits.len() > MAX_SCALE_BITS as usize {
        return None;
    }
    let digits = BigInt::parse_bytes(value.digits.as_bytes(), 10)?;
    let scale = num_traits::pow(BigInt::from(10u8), value.exp10.unsigned_abs() as usize);
    let q = if value.exp10 >= 0 {
        BigRational::from_integer(digits * scale)
    } else {
        BigRational::new(digits, scale)
    };
    (Scale::bits(&q) <= MAX_SCALE_BITS).then_some(q)
}
