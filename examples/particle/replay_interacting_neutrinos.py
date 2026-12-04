"""Replay the inputs for interacting_neutrinos.plumb outside the checker.

Install LINX at commit 9d461abcd40f0f9d54cbb671dde10886e37b0899.
The replay used Python 3.12, NumPy 2.5.5, SciPy 1.18.1 and JAX 0.12.1
in float64 mode. The positional inputs are the directory with the four
Planck PR3 post_BAO_lensing chains and .paramnames, and an output directory.
Copy the resulting JSON files into std/data and the generated endpoint rows
into interacting_neutrinos.plumb, then format and lock the library. The integrators
supply numeric input rows. Plumb checks the projection and comparisons.
"""

import argparse
import hashlib
import json
import os
from functools import partial
from pathlib import Path

os.environ["JAX_ENABLE_X64"] = "true"

import equinox as eqx
import jax
import jax.numpy as jp
import numpy as np
from diffrax import Kvaerno5
from linx import const
from linx.abundances import AbundanceModel
from linx.weak_rates import WeakRates
from scipy.integrate import solve_ivp
from scipy.interpolate import CubicSpline
from scipy.special import kv

# MeV and seconds. Thermodynamic constants match nudec_BSM's NuDec_Const.
ELECTRON_MASS = 0.510999
PLANCK_MASS = 1.220890e22
MEV_TO_PER_SECOND = 1 / 6.58212e-22


def species(T, mass, spin, fermion):
    if mass == 0 or mass / T > 100:
        return np.zeros(3)
    x = mass / T
    k = np.arange(1, 41)
    v = kv(np.arange(1, 4)[:, None], k * x)
    sign = (-1.0) ** (k + 1) if fermion else 1.0
    p = np.sum(sign * v[1] / k**2)
    r = np.sum(sign * v[0] / k)
    s = np.sum(sign * v[1])
    norm = spin * mass**2 * T**2 / (2 * np.pi**2)
    return norm * np.array([3 * p + x * r, p, (12 * p + 3 * x * r + x * x * s) / T])


def f(T, S):
    return 16 * (T**9 - S**9) + 7 * T**4 * S**4 * (T - S)


def thermal(mass, flavor, size):
    cnu = 7 * np.pi**2 / 120
    cg = np.pi**2 / 15
    t_start = 10.0
    t_fin = 0.0048
    t_samples = np.geomspace(t_start, t_fin, size)
    # Interpolating the EOS avoids repeated quadrature and keeps integration deterministic.
    temps = np.geomspace(0.003, 12, 1200)
    gamma = np.array(
        [
            species(T, ELECTRON_MASS, 4, True)
            + cg * np.array([T**4, T**4 / 3, 4 * T**3])
            for T in temps
        ]
    )
    em = CubicSpline(temps, gamma)
    vector = CubicSpline(temps, [species(T, mass, 3, False) for T in temps])

    def deriv(_, y):
        tg, te, tx, _, _ = y
        rz, pz, cz = vector(tx) if tx > temps[0] else (0.0, 0.0, 0.0)
        re, rx = cnu * te**4, 2 * cnu * tx**4
        rg, pg, cap = em(tg)
        H = MEV_TO_PER_SECOND * np.sqrt(
            8 * np.pi * (rg + re + rx + rz) / (3 * PLANCK_MASS**2)
        )
        coefficient = MEV_TO_PER_SECOND * (1.16e-11) ** 2 / np.pi**5
        weak_mixing = 0.223
        qe = coefficient * (
            2 * (1 + 4 * weak_mixing + 8 * weak_mixing**2) * f(tg, te) + f(tx, te)
        )
        qx = (
            2
            * coefficient
            * (
                2 * (1 - 4 * weak_mixing + 8 * weak_mixing**2) * f(tg, tx)
                - f(tx, te) / 2
            )
        )
        dtg = (-3 * H * (rg + pg) - qe - qx) / cap
        if flavor == "common":
            dte = dtx = (-4 * H * (re + rx) - 3 * H * (rz + pz) + qe + qx) / (
                4 * (re + rx) / tx + cz
            )
        else:
            dte = (-4 * H * re + qe) / (4 * re / te)
            dtx = (-4 * H * rx - 3 * H * (rz + pz) + qx) / (4 * rx / tx + cz)
        time_per_tg = tg / dtg
        return np.array([dtg, dte, dtx, H, 1.0]) * time_per_tg

    sol = solve_ivp(
        deriv,
        (np.log(t_start), np.log(t_fin)),
        [t_start, t_start, t_start, 0.0, 0.005],
        t_eval=np.log(t_samples),
        rtol=2e-10,
        atol=1e-12,
        method="LSODA",
    )
    assert sol.success, sol.message
    tg, te, tx, loga, ts = sol.y
    rg = em(tg)[:, 0]
    rz = vector(np.maximum(tx, temps[0]))[:, 0]
    # The equilibrium density is nonnegative; the tail spline can undershoot.
    rz = np.where(tx > temps[0], np.maximum(0.0, rz), 0.0)
    a = np.exp(loga - loga[-1]) * const.T0CMB / t_fin
    H = MEV_TO_PER_SECOND * np.sqrt(
        8 * np.pi * (rg + cnu * (te**4 + 2 * tx**4) + rz) / (3 * PLANCK_MASS**2)
    )
    return tg, te, tx, a, ts, H, rz


grid = np.array(
    [8, 5, 3, 2, 1.5, 1, 0.8, 0.6, 0.4, 0.2, 0.1, 0.07, 0.04, 0.02, 0.01, 0.0052]
)
weak = WeakRates()


def network(name, dense, sampling):
    return AbundanceModel(
        name,
        weak_rates=weak,
        save_history=dense,
        sampling_nTOp=sampling,
        solver=Kvaerno5(),
        rtol=2e-8,
        atol=2e-11,
    )


@eqx.filter_jit
def yields(model, inputs, q, tau, eta):
    tg, te, a, ts = inputs
    blank = jp.zeros_like(tg)
    # Supply a(t), t(T_gamma) from the full three-temperature solution. LINX
    # uses rho_nu here solely to recover T_nu_e for the weak collision integrals.
    return model(
        jp.pi**2 / 15 * tg**4,
        7 * jp.pi**2 / 120 * te**4,
        blank,
        blank,
        a_vec=a,
        t_vec=ts,
        nuclear_rates_q=q,
        tau_n_fac=tau,
        eta_fac=eta,
    )


@eqx.filter_jit
def sample_rates(inputs, tg):
    return weak.nTOp_rates(tg, inputs, const.me, jp.asarray(0.0))


def yd(y):
    return np.array([4 * y[5], y[2] / y[1]])


def solve_case(mass, flavor, inputs, bbns, propagate_rates):
    tg, te, tx, a, ts, H, rz = inputs
    neff = (11 / 4) ** (4 / 3) * (te[-1] ** 4 + 2 * tx[-1] ** 4) / (tg[-1] ** 4)
    rates = np.array(sample_rates(jp.array([tg, te]), jp.array(grid))).T / const.tau_n
    H_grid = np.interp(grid, tg[::-1], H[::-1])
    samples = np.array(
        [np.interp(grid, tg[::-1], col[::-1]) for col in [te, tx, ts, a, rz]]
    ).T
    samples[:, :2] /= grid[:, None]
    args = tuple(map(jp.asarray, (tg, te, a, ts)))
    print("CASE", mass, flavor, "N_eff", neff, flush=True)
    pr = {}
    for name, model in bbns.items():
        q = jp.zeros(len(model.nuclear_net.reactions))
        run = partial(yields, model, args, tau=jp.asarray(1.0), eta=jp.asarray(1.0))
        result = run(q)
        if model.save_history:
            final = np.array(result.evaluate(result.t1))
            abundances = np.array(jax.vmap(result.evaluate)(jp.array(samples[:, 2]))).T
            ratio = abundances[:, 0] / abundances[:, 1]
        else:
            final = np.array(result)
            ratio = np.zeros(len(grid))
        y = yd(final)
        data = {"y": y, "final": final, "ratio": ratio}
        if propagate_rates and model.save_history:
            # ± one lognormal rate scale at a time; both outputs from each run.
            v = []
            for i in range(len(q)):
                v.append(
                    (
                        yd(np.array(run(q.at[i].set(1.0)).evaluate(result.t1)))
                        - yd(np.array(run(q.at[i].set(-1.0)).evaluate(result.t1)))
                    )
                    / 2
                )
            v = np.array(v)
            data.update(responses=v, cov=v.T @ v)
        print(name, y, data.get("cov"), flush=True)
        pr.update({name + "_" + k: v for k, v in data.items()})
    return dict(t=grid, neff=neff, rates=rates, H=H_grid, samples=samples, **pr)


def comoving_entropy(mass, photon_temp, te_ratio, tx_ratio, scale):
    electron_rho, electron_pressure, _ = species(photon_temp, ELECTRON_MASS, 4, True)
    photon_rho = np.pi**2 * photon_temp**4 / 15
    em_entropy = (electron_rho + electron_pressure + 4 * photon_rho / 3) / photon_temp
    te, tx = te_ratio * photon_temp, tx_ratio * photon_temp
    neutrino_entropy = 7 * np.pi**2 * (te**3 + 2 * tx**3) / 90
    vector_rho, vector_pressure, _ = species(tx, mass, 3, False)
    vector_entropy = (vector_rho + vector_pressure) / tx
    return (
        np.array([em_entropy, neutrino_entropy, vector_entropy])
        * (scale / const.T0CMB) ** 3
    )


def write_artifacts(out, chains, cases, covariance):
    def write(file, **obj):
        raw = (json.dumps(obj, indent=2) + "\n").encode()
        (out / ("bbn_interacting_" + file + ".json")).write_bytes(raw)
        return hashlib.sha256(raw).hexdigest()

    def axis(name, items):
        return write(
            name + ".axes",
            schema_version="plumb.axis_manifest/v1",
            id="bbn_interacting_" + name + "_axes",
            items=[
                {"id": k, "role": role, "unit": "1", "coordinate": ""}
                for k, role in items
            ],
        )

    def number(x):
        return format(x, ".13g") if isinstance(x, (float, np.floating)) else str(x)

    def table(name, digest, columns, rows):
        write(
            name + ".table",
            schema_version="plumb.table/v1",
            id="bbn_interacting_" + name + "_table",
            axis_manifest_sha256=digest,
            columns=columns,
            rows=[
                {"label": k, "values": dict(zip(columns, map(number, v), strict=True))}
                for k, v in rows
            ],
        )

    def cov(name, digest, labels, values):
        write(
            name + ".cov",
            schema_version="plumb.matrix/v1",
            id="bbn_interacting_" + name + "_cov",
            axis_manifest_sha256=digest,
            labels=labels,
            includes=[],
            entries=[[number(v) for v in row] for row in values],
        )

    labels = ["yp", "dh"]
    bbn_rows = [("yp", "bbn.helium_mass_fraction"), ("dh", "bbn.deuterium_ratio")]
    digest = axis("observed", bbn_rows)
    L = np.linalg.cholesky(covariance)
    table(
        "observed",
        digest,
        ["value", "rate_he", "rate_d"],
        [("yp", ["0.2453", *L[0]]), ("dh", ["2.527e-5", *L[1]])],
    )
    cov("observed", digest, labels, [["0.00001156", "0"], ["0", "9e-14"]])

    root = "base_nnu_yhe_plikHM_TTTEEE_lowl_lowE_post_BAO_lensing"
    names = (chains / (root + ".paramnames")).read_text().splitlines()
    names = [line.split()[0].strip("*") for line in names if line.strip()]
    # PR3 full-grid members, in chain order.
    digests = [
        "8f680b3d6fa8d712d3b4770103f8e118c307a7f32ebb741f7e8f08527b342c79",
        "fe51aeb8599f7878b479aff04568995e5b683a117ca51d4a42476b46885a3591",
        "976e947a4a90bc39ed19e03731f87f476499d5b364d04962efab760535ae41d2",
        "53cc7f540519a43ad534e53f7805ed805acc67bdccaeb6be119f501debea34d1",
    ]
    for i, expected in enumerate(digests, 1):
        if (
            hashlib.sha256((chains / f"{root}_{i}.txt").read_bytes()).hexdigest()
            != expected
        ):
            raise ValueError(f"chain {i} does not match the Planck PR3 release")
    columns = [0, names.index("nnu") + 2, names.index("YpBBN") + 2]
    points = np.concatenate(
        [np.loadtxt(chains / f"{root}_{i}.txt", usecols=columns) for i in range(1, 5)]
    )
    weights, theta = points[:, 0], points[:, 1:]
    if len(weights) != 7888:
        raise ValueError("expected all 7,888 released burn-removed Planck+BAO rows")
    mean = np.average(theta, weights=weights, axis=0)
    cmb_cov = np.cov(theta.T, aweights=weights, ddof=0)
    cmb_rows = [("neff", "particle.delta_neff"), ("yp", "bbn.helium_mass_fraction")]
    digest = axis("planck", cmb_rows)
    table(
        "planck",
        digest,
        ["value"],
        [("neff", [mean[0] - 3.046]), ("yp", [mean[1]])],
    )
    cov("planck", digest, ["neff", "yp"], cmb_cov)

    endpoint_rows = [
        "-- Late temperature ratios and final nuclear number abundances from the interacting-neutrino replay.",
        "table interacting_replay_endpoints(mass_index, transport, late_te_ratio, late_tx_ratio, he4_per_baryon, d_per_baryon, h_per_baryon, primat_yp, primat_dh)",
    ]
    history_rows = []
    yields_rows = []
    for mass, transport, data in cases:
        for j, t in enumerate(data["t"]):
            history_rows.append(
                (
                    f"m{mass}_{transport}_t{j}",
                    [
                        mass,
                        transport,
                        t,
                        *data["samples"][j],
                        data["H"][j],
                        *data["rates"][j],
                        data["parth_ratio"][j],
                        *comoving_entropy(
                            mass, t, *data["samples"][j, :2], data["samples"][j, 3]
                        ),
                    ],
                )
            )
        _, p, d, _, _, he4, _, _ = data["parth_final"]
        yp_alt, dh_alt = data["primat_y"]
        label = f"m{mass}_{transport}"
        yields_rows.append((label, [mass, transport, he4, d, p, yp_alt, dh_alt]))
        late = np.where(data["t"] == 0.0052)[0].item()
        row = [mass, transport, *data["samples"][late, :2], he4, d, p, yp_alt, dh_alt]
        endpoint_rows.append(f"  | {label} => " + ", ".join(map(number, row)))
    (out / "interacting_replay_endpoints.plumb").write_text(
        "\n".join(endpoint_rows) + "\n"
    )
    digest = axis(
        "history", [(name, "bbn.thermal_history_grid") for name, _ in history_rows]
    )
    table(
        "history",
        digest,
        [
            "mass_index",
            "transport",
            "photon_mev",
            "te_ratio",
            "tx_ratio",
            "time_s",
            "scale_factor",
            "rho_vector_mev4",
            "hubble_per_s",
            "n_to_p_per_s",
            "p_to_n_per_s",
            "n_over_p",
            "em_entropy_a3_over_t0cubed",
            "neutrino_entropy_a3_over_t0cubed",
            "vector_entropy_a3_over_t0cubed",
        ],
        history_rows,
    )
    digest = axis(
        "yields", [(name, "bbn.thermal_yields_grid") for name, _ in yields_rows]
    )
    table(
        "yields",
        digest,
        [
            "mass_index",
            "transport",
            "he4_per_baryon",
            "d_per_baryon",
            "h_per_baryon",
            "primat_yp",
            "primat_dh",
        ],
        yields_rows,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("planck_chains", type=Path)
    parser.add_argument("output_dir", type=Path)
    args = parser.parse_args()
    args.output_dir.mkdir(parents=True, exist_ok=True)
    models = {
        "parth": network("key_PArthENoPE", True, 250),
        "primat": network("key_PRIMAT_2023", False, 250),
    }
    results = []
    for mass, transport, flavor in [
        (0, 0, "common"),
        (5, 0, "common"),
        (10, 0, "common"),
        (10, 1, "split"),
    ]:
        result = solve_case(
            mass,
            flavor,
            thermal(mass, flavor, 800),
            models,
            propagate_rates=(mass, transport) == (10, 0),
        )
        results.append((mass, transport, result))
    write_artifacts(
        args.output_dir, args.planck_chains, results, results[2][2]["parth_cov"]
    )


if __name__ == "__main__":
    main()
