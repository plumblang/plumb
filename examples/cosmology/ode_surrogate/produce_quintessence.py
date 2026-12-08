"""Propose a Chebyshev surrogate for exponential-potential quintessence.

Physics: Copeland, Liddle & Wands, Phys. Rev. D 57, 4686 (1998),
arXiv:gr-qc/9711068v2, Eqs. (6)-(7) for x = kappa phidot / (sqrt(6) H)
and y = kappa sqrt(V) / (sqrt(3) H) with N = ln a, V = V0 exp(-lambda kappa phi)
and dust (gamma = 1). The surrogate tracks x and v = ln y:

    x' = -3 x + lambda sqrt(3/2) y^2 + x q,    v' = -lambda sqrt(3/2) x + q,
    q  = (3/2) (1 + x^2 - y^2),

from x = 0, y = 0.3 at N = -1 (a field released from rest) to N = 0, for lambda in
[0.5, 1]. Omega_phi = x^2 + y^2 and w_phi = (x^2 - y^2) / (x^2 + y^2) follow
from Eqs. (9)-(10).

This script is an untrusted proposer. Plumb never runs it: quintessence.plumb
checks the written coefficients against the equations above with its own
outward-rounded arithmetic. Reproduce with Python 3.12, NumPy 2.3.5 and
SciPy 1.16.3 (no network):

    python3 examples/cosmology/ode_surrogate/produce_quintessence.py
    plumb lock examples

The script rewrites examples/data/quintessence*.json and prints the
residual and error it measured on the rounded coefficients.
"""

import json
from decimal import Decimal
from pathlib import Path

import numpy as np
from numpy.polynomial import chebyshev as C
from scipy.integrate import solve_ivp

N_START, N_END = -1, 0
LAMBDA_LO, LAMBDA_HI = Decimal("0.5"), Decimal("1")
Y_START = Decimal("0.3")
DEGREE_N, DEGREE_LAMBDA = 10, 4
DIGITS = 13
ROOT = Path(__file__).resolve().parents[2] / "data"
SQRT_3_2 = np.sqrt(1.5)


def rhs(_n, state, lam):
    x, v = state
    y2 = np.exp(2 * v)
    q = 1.5 * (1 + x * x - y2)
    return [-3 * x + lam * SQRT_3_2 * y2 + x * q, -lam * SQRT_3_2 * x + q]


def jacobian(x, v, lam):
    y2 = np.exp(2 * v)
    q = 1.5 * (1 + x * x - y2)
    return [[-3 + q + 3 * x * x, (2 * lam * SQRT_3_2 - 3 * x) * y2], [-lam * SQRT_3_2 + 3 * x, -3 * y2]]


def solve(lam, n):
    start = [0.0, float(np.log(float(Y_START)))]
    out = solve_ivp(rhs, (N_START, N_END), start, args=(lam,), t_eval=n, method="DOP853", rtol=1e-13, atol=1e-15)
    assert out.success, out.message
    return out.y


def unit_n(n):
    return (2 * n - (N_START + N_END)) / (N_END - N_START)


def unit_lambda(lam):
    lo, hi = float(LAMBDA_LO), float(LAMBDA_HI)
    return (2 * lam - lo - hi) / (hi - lo)


def interpolate():
    """Tensor Chebyshev interpolant on first-kind nodes in N and lambda."""
    un = np.cos(np.pi * (np.arange(DEGREE_N + 1) + 0.5) / (DEGREE_N + 1))
    ul = np.cos(np.pi * (np.arange(DEGREE_LAMBDA + 1) + 0.5) / (DEGREE_LAMBDA + 1))
    n_nodes = N_START + (un + 1) / 2 * (N_END - N_START)
    lambdas = float(LAMBDA_LO) + (ul + 1) / 2 * float(LAMBDA_HI - LAMBDA_LO)
    order = np.argsort(n_nodes)
    values = np.zeros((2, DEGREE_N + 1, DEGREE_LAMBDA + 1))
    for j, lam in enumerate(lambdas):
        values[:, order, j] = solve(lam, n_nodes[order])
    vn, vl = C.chebvander(un, DEGREE_N), C.chebvander(ul, DEGREE_LAMBDA)
    return [np.linalg.solve(vn, np.linalg.solve(vl, values[c].T).T) for c in range(2)]


def rounded(coefficients):
    text = [[[f"{value:.{DIGITS - 1}e}" for value in row] for row in c] for c in coefficients]
    exact = [np.array([[float(Decimal(s)) for s in row] for row in c]) for c in text]
    return text, exact


def measure(coefficients):
    """Residual, error to a tight solve, and the logarithmic norm on each N slab of the surrogate."""
    n = np.linspace(N_START, N_END, 601)
    residual = error = 0.0
    log_norm = np.full(len(n), -np.inf)
    derivative = [C.chebder(c, axis=0) * 2 / (N_END - N_START) for c in coefficients]
    for lam in np.linspace(float(LAMBDA_LO), float(LAMBDA_HI), 41):
        u, w = unit_n(n), unit_lambda(lam) + 0 * n
        x, v = (C.chebval2d(u, w, c) for c in coefficients)
        dx, dv = (C.chebval2d(u, w, d) for d in derivative)
        fx, fv = rhs(n, [x, v], lam)
        residual = max(residual, np.max(np.abs(dx - fx)), np.max(np.abs(dv - fv)))
        exact = solve(lam, n)
        error = max(error, np.max(np.abs(exact[0] - x)), np.max(np.abs(exact[1] - v)))
        (jxx, jxv), (jvx, jvv) = jacobian(x, v, lam)
        log_norm = np.maximum(log_norm, np.maximum(jxx + np.abs(jxv), jvv + np.abs(jvx)))
    return n, residual, error, log_norm


def gronwall(n, residual, log_norm):
    """The chained slab bound Plumb applies, with the logarithmic norm padded for the tube."""
    bound = worst = 0.0
    for k in range(len(n) - 1):
        h = n[k + 1] - n[k]
        growth = np.exp((max(log_norm[k], log_norm[k + 1]) + 0.1) * h)
        worst = max(worst, (bound + residual * h) * max(1.0, growth))
        bound = bound * growth + residual * h * max(1.0, growth)
    return worst


def ceiling(value, digits=1):
    exponent = int(np.floor(np.log10(value)))
    scale = Decimal(10) ** (exponent - digits + 1)
    return (Decimal(float(value)) / scale).to_integral_value(rounding="ROUND_CEILING") * scale


def main():
    text, exact = rounded(interpolate())
    n, residual, error, log_norm = measure(exact)
    claimed_residual = ceiling(2 * residual)
    claimed_error = ceiling(2 * gronwall(n, float(claimed_residual), log_norm))
    rows = [f"t{i}" for i in range(DEGREE_N + 1)]
    columns = ["i"] + [f"x{j}" for j in range(DEGREE_LAMBDA + 1)] + [f"v{j}" for j in range(DEGREE_LAMBDA + 1)]
    write(
        "quintessence.axes.json",
        {
            "schema_version": "plumb.axis_manifest/v1",
            "id": "quintessence_chebyshev_orders",
            "items": [
                {"id": row, "role": "quintessence.chebyshev_coefficient", "unit": "1", "coordinate": f"i={i}"}
                for i, row in enumerate(rows)
            ],
        },
    )
    write(
        "quintessence.table.json",
        {
            "schema_version": "plumb.table/v1",
            "id": "quintessence_chebyshev_coefficients",
            "columns": columns,
            "rows": [
                {
                    "label": row,
                    "values": {"i": str(i)}
                    | {f"x{j}": text[0][i][j] for j in range(DEGREE_LAMBDA + 1)}
                    | {f"v{j}": text[1][i][j] for j in range(DEGREE_LAMBDA + 1)},
                }
                for i, row in enumerate(rows)
            ],
        },
    )
    write(
        "quintessence_certificate.axes.json",
        {
            "schema_version": "plumb.axis_manifest/v1",
            "id": "quintessence_certificate",
            "items": [{"id": "bounds", "role": "quintessence.certificate", "unit": "1", "coordinate": "N=0"}],
        },
    )
    write(
        "quintessence_certificate.table.json",
        {
            "schema_version": "plumb.table/v1",
            "id": "quintessence_certificate",
            "columns": ["n_start", "n_end", "lambda_lo", "lambda_hi", "y_start", "residual", "error"],
            "rows": [
                {
                    "label": "bounds",
                    "values": {
                        "n_start": str(N_START),
                        "n_end": str(N_END),
                        "lambda_lo": str(LAMBDA_LO),
                        "lambda_hi": str(LAMBDA_HI),
                        "y_start": str(Y_START),
                        "residual": f"{claimed_residual:f}",
                        "error": f"{claimed_error:f}",
                    },
                }
            ],
        },
    )
    print(f"measured residual {residual:.3e}, claimed {claimed_residual}")
    print(f"error to the DOP853 solve {error:.3e}, largest log-norm {np.max(log_norm):.3f}, claimed {claimed_error}")


def write(name, document):
    (ROOT / name).write_text(json.dumps(document, indent=1) + "\n")


if __name__ == "__main__":
    main()
