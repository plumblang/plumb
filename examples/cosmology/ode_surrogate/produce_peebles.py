"""Propose a piecewise Chebyshev surrogate for hydrogen recombination.

Physics: the effective three-level atom of Peebles, ApJ 153, 1 (1968), in the
form of Seager, Sasselov & Scott, ApJ 523, L1 (1999), Eq. (1), for hydrogen
alone with the matter temperature equal to the radiation temperature:

    dx/dt = -C [alpha_B n_H x^2 - beta_B (1 - x) exp(-h nu_alpha / k T)],
    C = (1 + K Lambda n_H (1 - x)) / (1 + K (Lambda + beta_B) n_H (1 - x)),
    beta_B = alpha_B (2 pi m_e k T / h^2)^(3/2) exp(-h nu_2s / k T),
    K = lambda_alpha^3 / (8 pi H),

with the case-B coefficient of Pequignot, Petitjean & Boisson, A&A 251, 680
(1991), times the RECFAST fudge factor F = 1.14:
alpha_B = F 1e-19 m^3/s 4.309 t^-0.6166 / (1 + 0.6703 t^0.5300), t = T / 1e4 K.
Lambda = 8.2245809 s^-1, the Lyman-alpha and ionization wavenumbers
8.225916453e6 m^-1 and 1.096787737e7 m^-1 and m_H = 1.673575e-27 kg are the
RECFAST 1.5 values; h nu_2s = h nu_ion / 4 and h nu_alpha = 3 h nu_ion / 4.
The background is flat with T0 = 2.7255 K, omega_m = 0.1430, h = 0.6736,
N_eff = 3.046 relativistic neutrinos, Y_p = 0.245 and omega_b in
[0.0214, 0.0234]. The independent variable increases as ln a and equals -8.0067
at a = 1/3001. The fitted state is the neutral fraction u = 1 - x.

The history starts from Saha equilibrium at z = 3000 and is solved with
Radau. The surrogate is fitted to that solution on two pieces around the
visibility maximum, from -7.01 to -6.97. The script reports how far the
surrogate starts from the solution; peebles.plumb takes that distance, with
margin, as its premise for the earlier history.

This script is an untrusted proposer. Plumb never runs it: peebles.plumb
checks the written coefficients against the equations above with its own
outward-rounded arithmetic. Reproduce with Python 3.12, NumPy 2.3.5 and
SciPy 1.16.3 (no network):

    python3 examples/cosmology/ode_surrogate/produce_peebles.py
    plumb lock examples

The script rewrites examples/data/peebles*.json and prints the residual,
error and chained bound it measured on the rounded coefficients.
"""

import json
from decimal import Decimal
from functools import cache
from pathlib import Path

import numpy as np
from numpy.polynomial import chebyshev as C
from scipy.integrate import solve_ivp

CUTS = [Decimal(s) for s in ["-7.01", "-6.99", "-6.97"]]
WB_LO, WB_HI = Decimal("0.0214"), Decimal("0.0234")
DEGREE_N, DEGREE_WB = 5, 3
RESIDUAL, ERROR = Decimal("1e-4"), Decimal("1e-5")
DIGITS = 14
Z_DEEP = 3000.0
N_DEEP = -8.0067
ROOT = Path(__file__).resolve().parents[2] / "data"

SPEED = 299792458.0
PLANCK = 6.62607015e-34
BOLTZMANN = 1.380649e-23
ELECTRON = 9.1093837139e-31
GRAVITY = 6.67430e-11
PARSEC = 648000 / np.pi * 149597870700.0
HYDROGEN = 1.673575e-27
ION, ALPHA, TWO_PHOTON, FUDGE = 1.096787737e7, 8.225916453e6, 8.2245809, 1.14
T0, OMEGA_M, LITTLE_H, N_EFF, HELIUM = 2.7255, 0.1430, 0.6736, 3.046, 0.245

H100 = 1e5 / (1e6 * PARSEC)
RHO_CRIT_100 = 3 * H100**2 / (8 * np.pi * GRAVITY)
A_RAD = 4 * 2 * np.pi**5 * BOLTZMANN**4 / (15 * PLANCK**3 * SPEED**2) / SPEED
OMEGA_GAMMA = A_RAD * T0**4 / (SPEED**2 * RHO_CRIT_100)
OMEGA_R = OMEGA_GAMMA * (1 + 7 / 8 * (4 / 11) ** (4 / 3) * N_EFF)
OMEGA_L = LITTLE_H**2 - OMEGA_M - OMEGA_R
E_ION = PLANCK * SPEED * ION


def background(n, wb):
    inverse_a = (1 + Z_DEEP) * np.exp(N_DEEP - n)
    temperature = T0 * inverse_a
    hubble = H100 * np.sqrt(OMEGA_M * inverse_a**3 + OMEGA_R * inverse_a**4 + OMEGA_L)
    hydrogen = (1 - HELIUM) * wb * RHO_CRIT_100 / HYDROGEN * inverse_a**3
    return temperature, hubble, hydrogen


def rates(n, wb):
    temperature, hubble, hydrogen = background(n, wb)
    t = temperature / 1e4
    alpha = FUDGE * 1e-19 * 4.309 * t**-0.6166 / (1 + 0.6703 * t**0.5300)
    thermal = (2 * np.pi * ELECTRON * BOLTZMANN * temperature / PLANCK**2) ** 1.5
    beta = alpha * thermal * np.exp(-E_ION / (4 * BOLTZMANN * temperature))
    k = (1 / ALPHA) ** 3 / (8 * np.pi * hubble)
    balance = thermal * np.exp(-E_ION / (BOLTZMANN * temperature)) / hydrogen
    return alpha * hydrogen / hubble, k * TWO_PHOTON * hydrogen, k * (TWO_PHOTON + beta) * hydrogen, balance


def saha_neutral(balance):
    return 4 / (np.sqrt(balance) + np.sqrt(balance + 4)) ** 2


def rate(n, u, wb):
    scale, a, b, balance = rates(n, wb)
    equilibrium = saha_neutral(balance)
    return scale * (1 + a * u) / (1 + b * u) * (equilibrium - u) * (2 - u - equilibrium + balance)


def slope(n, u, wb):
    scale, a, b, balance = rates(n, wb)
    equilibrium = saha_neutral(balance)
    denominator = 1 + b * u
    c = (1 + a * u) / denominator
    net = (equilibrium - u) * (2 - u - equilibrium + balance)
    return scale * ((a - b) / denominator**2 * net - c * (2 - 2 * u + balance))


@cache
def solve(wb):
    initial = saha_neutral(rates(N_DEEP, wb)[-1])
    out = solve_ivp(
        lambda n, y: [rate(n, y[0], wb)],
        (N_DEEP, float(CUTS[-1])),
        [initial],
        jac=lambda n, y: [[slope(n, y[0], wb)]],
        method="Radau",
        rtol=1e-13,
        atol=1e-16,
        dense_output=True,
    )
    assert out.success, out.message
    return lambda n: out.sol(n)[0]


def unit(value, lo, hi):
    return (2 * value - lo - hi) / (hi - lo)


def interpolate(lo, hi):
    """Tensor Chebyshev interpolant of the history from Saha at z = 3000 on first-kind nodes."""
    un = np.cos(np.pi * (np.arange(DEGREE_N + 1) + 0.5) / (DEGREE_N + 1))
    uw = np.cos(np.pi * (np.arange(DEGREE_WB + 1) + 0.5) / (DEGREE_WB + 1))
    nodes = lo + (un + 1) / 2 * (hi - lo)
    baryons = float(WB_LO) + (uw + 1) / 2 * float(WB_HI - WB_LO)
    values = np.array([solve(wb)(nodes) for wb in baryons]).T
    vn, vw = C.chebvander(un, DEGREE_N), C.chebvander(uw, DEGREE_WB)
    return np.linalg.solve(vn, np.linalg.solve(vw, values.T).T)


def rounded(coefficients):
    text = [[f"{value:.{DIGITS - 1}e}" for value in row] for row in coefficients]
    return text, np.array([[float(Decimal(s)) for s in row] for row in text])


def evaluate(coefficients, lo, hi, n, wb):
    return C.chebval2d(unit(n, lo, hi), unit(wb, float(WB_LO), float(WB_HI)) + 0 * n, coefficients)


def measure(coefficients, lo, hi):
    """Residual, error to the Saha-started solve and the logarithmic norm on each slab."""
    n = np.linspace(lo, hi, 801)
    derivative = C.chebder(coefficients, axis=0) * 2 / (hi - lo)
    residual = error = 0.0
    log_norm = np.full(len(n), -np.inf)
    for wb in np.linspace(float(WB_LO), float(WB_HI), 21):
        x = evaluate(coefficients, lo, hi, n, wb)
        dx = evaluate(derivative, lo, hi, n, wb)
        residual = max(residual, np.max(np.abs(dx - rate(n, x, wb))))
        error = max(error, np.max(np.abs(x - solve(wb)(n))))
        log_norm = np.maximum(log_norm, slope(n, x, wb))
    return n, residual, error, log_norm


def gronwall(n, start, residual, log_norm):
    """Estimate the chained error to propose tube widths."""
    bound = worst = start
    for k in range(len(n) - 1):
        h = n[k + 1] - n[k]
        z = (max(log_norm[k], log_norm[k + 1]) + 0.1) * h
        phi = np.expm1(z) / z if z else 1.0
        bound = bound * np.exp(z) + residual * h * phi
        worst = max(worst, bound)
    return worst, bound


def ceiling(value, digits=1):
    exponent = int(np.floor(np.log10(value)))
    scale = Decimal(10) ** (exponent - digits + 1)
    return (Decimal(float(value)) / scale).to_integral_value(rounding="ROUND_CEILING") * scale


def main():
    baryons = np.linspace(float(WB_LO), float(WB_HI), 21)
    pieces, carry, previous = [], None, None
    for k, (lo, hi) in enumerate(zip(map(float, CUTS), map(float, CUTS[1:]))):
        text, exact = rounded(interpolate(lo, hi))
        n, residual, error, log_norm = measure(exact, lo, hi)
        if previous is None:
            miss = max(abs(evaluate(exact, lo, hi, np.array([lo]), wb)[0] - solve(wb)(lo)) for wb in baryons)
            carry = float(ceiling(2 * miss))
            print(f"surrogate starts {miss:.3e} from the solution at {lo}; state the initial tolerance {ceiling(2 * miss)}")
            start = carry
        else:
            plo, phi, pexact = previous
            jump = max(
                abs(evaluate(exact, lo, hi, np.array([lo]), wb)[0] - evaluate(pexact, plo, phi, np.array([lo]), wb)[0])
                for wb in baryons
            )
            start = carry + jump
        worst, end = gronwall(n, start, float(RESIDUAL), log_norm)
        assert residual < float(RESIDUAL) / 10 and worst < float(ERROR) / 2, (residual, worst)
        carry = 2 * end
        pieces.append((text, RESIDUAL, ERROR))
        previous = (lo, hi, exact)
        print(
            f"piece {k} [{lo}, {hi}]: residual {residual:.3e} (claimed {RESIDUAL}), error to the Radau solve "
            f"{error:.3e}, log-norm in [{np.min(log_norm):.1f}, {np.max(log_norm):.1f}], start {start:.3e}, "
            f"chained bound {worst:.3e} (claimed {ERROR})"
        )

    rows = [f"t{i}" for i in range(DEGREE_N + 1)]
    columns = ["i"] + [f"w{j}" for j in range(DEGREE_WB + 1)]
    write(
        "peebles.axes.json",
        {
            "schema_version": "plumb.axis_manifest/v1",
            "id": "peebles_chebyshev_orders",
            "items": [
                {"id": row, "role": "recombination.chebyshev_coefficient", "unit": "1", "coordinate": f"i={i}"}
                for i, row in enumerate(rows)
            ],
        },
    )
    for k, (text, _, _) in enumerate(pieces):
        write(
            f"peebles_piece{k}.table.json",
            {
                "schema_version": "plumb.table/v1",
                "id": f"peebles_piece{k}",
                "columns": columns,
                "rows": [
                    {"label": row, "values": {"i": str(i)} | {f"w{j}": text[i][j] for j in range(DEGREE_WB + 1)}}
                    for i, row in enumerate(rows)
                ],
            },
        )
    write(
        "peebles_bounds.axes.json",
        {
            "schema_version": "plumb.axis_manifest/v1",
            "id": "peebles_bounds",
            "items": [
                {"id": f"piece{k}", "role": "recombination.piece_bounds", "unit": "1", "coordinate": f"piece={k}"}
                for k in range(len(pieces))
            ],
        },
    )
    write(
        "peebles_bounds.table.json",
        {
            "schema_version": "plumb.table/v1",
            "id": "peebles_bounds",
            "columns": ["n_start", "n_end", "residual", "error"],
            "rows": [
                {
                    "label": f"piece{k}",
                    "values": {
                        "n_start": str(CUTS[k]),
                        "n_end": str(CUTS[k + 1]),
                        "residual": f"{residual:f}",
                        "error": f"{error:f}",
                    },
                }
                for k, (_, residual, error) in enumerate(pieces)
            ],
        },
    )


def write(name, document):
    (ROOT / name).write_text(json.dumps(document, indent=1) + "\n")


if __name__ == "__main__":
    main()
