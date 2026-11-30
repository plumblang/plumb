# 8. Standard Library (`std/`) Reference

Plumb ships an independently verified, lockfile-pinned standard library (`std/`, verified by `std/lock.json` and embedded inside the `plumb` binary).

To inspect the exact verbatim source of any `std` module from the CLI at any time, run:

```sh
plumb doc std.core
plumb doc std.astronomy.cepheids
plumb doc std.cosmology.hubble_ladder
```

## Core & Domain Foundations

| Module | What it provides |
| --- | --- |
| `std.core` | Exact SI 2019 & IAU conventions (`c : m/s`, `h : kg*m^2/s`, `hbar : kg*m^2/s`, `k_B : J/K`, `AU : m`, `pc : m`), CODATA 2022 point conventions (`m_e : kg`, `G : m^3/kg/s^2`), empirical CODATA 2022 measurements (`m_e_codata2022`, `G_codata2022`), and assumptions (`calibration.codata_2022`, `stat.codata_gaussian`). |
| `std.cosmology` | Imports `std.core`; defines `E_flat (z: Dimensionless) (Omega_m: Dimensionless): Dimensionless` and `I_flat (z: Dimensionless) (Omega_m: Dimensionless): Dimensionless`. |
| `std.atomic`, `std.fields`, `std.gauge`, `std.gravity`, `std.kinematics`, `std.leptons`, `std.photometry`, `std.quantum`, `std.relativity`, `std.statistics` | Domain entry modules re-exporting `std.core`. |

## The Astronomical & Cosmological Distance Ladder

Plumb's `std/` builds both branches of the Hubble constant ($H_0$) ladder cleanly from first principles:

```text
std.core
  ├── std.astronomy.parallax          (Geometric anchors + angular parallax kinematics)
  │     └── std.astronomy.cepheids    (NIR Wesenheit P-L-Z + shared HST zp_phot & ceph_metal_sys)
  │           └── std.astronomy.sne_ia (SH0ES 2022 M_B^0, a_B, local H0 — zero PhysicalOntology)
  │
  └── std.cosmology
        └── std.cosmology.recombination  (Baryon-photon plasma sound speed & certified r_d integral)
              └── std.cosmology.cmb_bao  (Planck 2018 H0 & r_d + official 13-row DESI DR2 BAO)
                    │
                    ▼
        std.cosmology.hubble_ladder   (Joint network comparing both branches honestly)
```

### `std.astronomy.parallax`
- **Assumptions:** `calibration.gaia_edr3_zp_model`, `calibration.ngc4258_maser_disk`, `calibration.lmc_deb_sb`, `stat.gaussian_geometric`, `stat.box_bound_modeling`.
- **Shared bounded systematic:** `gaia_edr3_zp : abs(delta) <= 0.015 mas`.
- **Functions:**
  - `parallax_from_mu (mu: mag): mas`
  - `distance_from_mu (mu: mag): Mpc`
- **Measurements (zero `PhysicalOntology`):**
  - `ngc4258_maser: Scalar[distance_megamaser, Mpc]`: $7.576 \pm 0.082\text{ (stat)} \pm 0.076\text{ (bounded sys) Mpc}$.
  - `lmc_deb: Scalar[modulus_lmc, mag]`: $18.477 \pm 0.004\text{ (stat)} \pm 0.026\text{ (bounded sys) mag}$.

### `std.astronomy.cepheids`
- **Assumptions:** `calibration.hst_wfc3_photometry`, `calibration.cepheid_metallicity`, `stat.gaussian_cepheid` (plus all `std.astronomy.parallax` exports).
- **Shared Gaussian nuisance:** `zp_phot: mag ~ gaussian(sigma := 0.015 mag)` (HST WFC3 NIR photometric zero-point).
- **Shared bounded systematic:** `ceph_metal_sys: abs(delta) <= 0.020 mag` (Cepheid metallicity scale).
- **Function:** `wesenheit_plz (mu: mag) (M_H_W: mag) (b_W: mag) (Z_W: mag) (P: d) (dOH: Dimensionless): mag`.

### `std.astronomy.sne_ia`
- **Assumptions:** `calibration.shoes_2022_baseline`, `calibration.sn_standardization`, `regime.low_z_cosmography`, `stat.gaussian_shoes` (plus all `std.astronomy.cepheids` exports).
- **Function:** `h0_from_mb_ab (M_B: mag) (a_B: Dimensionless): km/s/Mpc`.
- **Lineage origin:** `shoes_2022_joint_fit` (`derived from ngc4258_maser, lmc_deb`).
- **Inferences (zero `PhysicalOntology` — calibration + low-$z$ cosmography only):**
  - `shoes_hubble_flow_aB`: $0.714158 \pm 0.001769$ (`derived from shoes_2022_joint_fit`).
  - `shoes_2022_mb0`: $-19.253 \pm 0.027\text{ mag}$ (`derived from shoes_2022_joint_fit`).
  - `shoes_2022_h0`: $73.04 \pm 1.01\text{ km/s/Mpc}$ (`derived from shoes_2022_mb0, shoes_hubble_flow_aB`).
- Because `shoes_2022_mb0` and `shoes_hubble_flow_aB` share `shoes_2022_joint_fit`, Plumb refuses to treat them as independent Gaussians in a joint compare!

### `std.cosmology.recombination`
- **Explicit `PhysicalOntology` & regime assumptions:** `ontology.cold_dark_matter`, `ontology.standard_neutrinos_neff3046`, `ontology.standard_bbn_recombination`, `regime.flat_lcdm_background`.
- **Convention:** `H100: km/s/Mpc := 100 km/s/Mpc`.
- **Functions:**
  - `baryon_photon_ratio (a: Dimensionless) (omega_b: Dimensionless) (omega_gamma: Dimensionless): Dimensionless`
  - `sound_speed_over_c (a: Dimensionless) (omega_b: Dimensionless) (omega_gamma: Dimensionless): Dimensionless`
  - `r_d_comoving (a_d: Dimensionless) (omega_b: Dimensionless) (omega_m: Dimensionless) (omega_r: Dimensionless) (omega_gamma: Dimensionless) (h: Dimensionless): Mpc`

### `std.cosmology.cmb_bao`
- **Assumptions:** `regime.template_near_fiducial`, `calibration.supplied_ruler`, `stat.gaussian_compressed` (plus all `std.cosmology.recombination` exports).
- **Pinned DESI DR2 13-row `ALL_GCcomb` artifacts:** `desi_dr2_axes`, `desi_dr2_values`, `desi_dr2_cov` (`std/data/desi_dr2_bao.*.json`).
- **Inferences:**
  - `desi_dr2_bao: Vector[desi_dr2_axes, Dimensionless]`: conditioned on `fiducial_lcdm_template` (`ontology.cold_dark_matter`, `regime.template_near_fiducial`).
  - `planck_2018_base_lcdm_posterior`: shared lineage origin for Planck 2018 VI base-$\Lambda$CDM marginals.
  - `planck_2018_rd`: $147.09 \pm 0.26\text{ Mpc}$ (`derived from planck_2018_base_lcdm_posterior`).
  - `planck_2018_h0`: $67.36 \pm 0.54\text{ km/s/Mpc}$ (`derived from planck_2018_base_lcdm_posterior`).
- **Scaling claim:** `desi_dr2_free_ruler_scaling` proves BAO ratios alone constrain only the product $H_0 \cdot r_d$.

### `std.cosmology.hubble_ladder`
- **Theory & Bridges:** `flat_lcdm_hubble_network` with bridges `lcdm_shoes_h0`, `lcdm_planck_h0`, `lcdm_planck_rd`, and `lcdm_desi_dr2`.
- **Verified comparisons:**
  - `planck_vs_shoes_h0`: certified `conflict (certified_enclosure)` ($\chi^2 = 322624 / 13117 \approx 24.60 > 16$).
  - `desi_shoes_rd_honest`: certified `compared` witness across DESI DR2 BAO + SH0ES $H_0$ + Planck $r_d$ ($\chi^2_{\text{hi}} \approx 22.90 \le 25$).

## Stacking Your Own Check on `std/`

You can import any `std/` module directly without copying numbers or data files:

<!-- plumb:check -->
```plumb
import std.cosmology.hubble_ladder

compare custom_h0_box_check: planck_2018_h0, shoes_2022_h0 ~ flat_lcdm_hubble_network
  at H0 in [65 km/s/Mpc, 75 km/s/Mpc], r_d := 147.09 Mpc, Omega_m := 0.3
  accept chi2 <= 20
  expect conflict certified_enclosure
  := by consistency_graph
```
