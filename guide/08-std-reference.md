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
| `std.core` | Exact SI 2019 & IAU conventions (`c : m/s`, `h : kg*m^2/s`, `hbar : kg*m^2/s`, `k_B : J/K`, `AU : m`, `pc : m`), CODATA 2022 point conventions (`m_e : kg`, `G : m^3/kg/s^2`), roles `codata.electron_mass : kg` and `codata.newton_G : m^3/kg/s^2` with their empirical CODATA 2022 measurements (`m_e_codata2022`, `G_codata2022`), and assumptions (`calibration.codata_2022`, `stat.codata_gaussian`). |
| `std.cosmology` | Imports `std.core`; defines `E_flat (z: Dimensionless) (Omega_m: Dimensionless): Dimensionless` and `I_flat (z: Dimensionless) (Omega_m: Dimensionless): Dimensionless`; declares roles `cosmo.hubble_constant : km/s/Mpc`, `cosmo.drag_horizon : Mpc`, `cosmo.omega_m : Dimensionless`, and the BAO distance ratios `bao.d_m_over_r_d`, `bao.d_h_over_r_d`, `bao.d_v_over_r_d` (all `Dimensionless`). |
| `std.atomic` | Imports `std.cosmology`. Roles `hydrogen.lamb_2s_2p : MHz`, `atomic.fine_structure_alpha_inv`, `atomic.fine_structure_alpha`, `atomic.alpha_ratio_espresso`, `atomic.alpha_log_slope` (all `Dimensionless`) and `atomic.alpha_drift : 1/yr`; the fine-structure-constant records and the frozen scope `std.atomic.alpha_variation_audit` (see below). |
| `std.gravity` | Roles `gravity.ppn_gamma_minus_one : Dimensionless` and `gravity.yukawa_range_limit_unit_strength : um`. |
| `std.kinematics` | Role `kinematics.v_los : km/s`. |
| `std.leptons` | Role `lepton.a_mu_e11 : Dimensionless`. |
| `std.materials` | Imports `std.atomic` and `std.thermo`. Exact `e_charge : C`, `R_K : Ohm`, `K_J : Hz/V`; quantum Hall universality, superconducting gap ratios and the diamond heat capacity (see below). |
| `std.math.rational` | Lean proof that two equal half-weights sum to one. |
| `std.photometry` | Role `photometry.peak_mag_b : mag`. |
| `std.quantum` | Role `bell.chsh_s : Dimensionless`, theories `bell_local_causal` ($S \le 2$) and `bell_quantum` ($S \le 2\sqrt{2}$), condition `chsh_within`, and the loophole-free record `storz_2023` ($S = 2.0747 \pm 0.0033$), which exceeds the local bound by $249/11 \approx 22.6$ standard errors. |
| `std.relativity` | Role `grb.lag_high_minus_low : s`. |
| `std.statistics` | Role `statistics.shared_mean : Dimensionless`. |
| `std.thermo` | Imports `std.core`. Exact `N_A : 1/mol`, `R_gas : J/mol/K`, `sigma_SB : W/m^2/K^4`, `a_rad : J/m^3/K^4`; Carnot and Curzon-Ahlborn efficiency claims; roles `cosmo.cmb_temperature : K` and `cosmo.omega_gamma`, the record `cmb_temperature_fixsen2009` ($2.72548 \pm 0.00057$ K) and the reduction `omega_gamma_from_tcmb`. |
| `std.fields`, `std.gauge` | Domain entry modules re-exporting `std.core`. |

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
- **Roles:** `astro.distance_megamaser : Mpc`, `astro.modulus_lmc : mag`.
- **Measurements (zero `PhysicalOntology`):**
  - `ngc4258_maser: Scalar[astro.distance_megamaser]`: $7.576 \pm 0.082\text{ (stat)} \pm 0.076\text{ (bounded sys) Mpc}$.
  - `lmc_deb: Scalar[astro.modulus_lmc]`: $18.477 \pm 0.004\text{ (stat)} \pm 0.026\text{ (bounded sys) mag}$.

### `std.astronomy.cepheids`
- **Assumptions:** `calibration.hst_wfc3_photometry`, `calibration.cepheid_metallicity`, `stat.gaussian_cepheid` (plus all `std.astronomy.parallax` exports).
- **Shared Gaussian nuisance:** `zp_phot: mag ~ gaussian(sigma := 0.015 mag)` (HST WFC3 NIR photometric zero-point).
- **Shared bounded systematic:** `ceph_metal_sys: abs(delta) <= 0.020 mag` (Cepheid metallicity scale).
- **Function:** `wesenheit_plz (mu: mag) (M_H_W: mag) (b_W: mag) (Z_W: mag) (P: d) (dOH: Dimensionless): mag`.

### `std.astronomy.sne_ia`
- **Assumptions:** `calibration.shoes_2022_baseline`, `calibration.sn_standardization`, `regime.low_z_cosmography`, `stat.gaussian_shoes` (plus all `std.astronomy.cepheids` exports).
- **Function:** `h0_from_mb_ab (M_B: mag) (a_B: Dimensionless): km/s/Mpc`.
- **Roles:** `astro.joint_fit_lineage`, `astro.hubble_intercept` (both `Dimensionless`), `astro.sn_ia_fiducial_mB : mag`; `shoes_2022_h0` records `cosmo.hubble_constant` from `std.cosmology`.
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
  - `planck_2018_rd: Scalar[cosmo.drag_horizon]`: $147.09 \pm 0.26\text{ Mpc}$ (`derived from planck_2018_base_lcdm_posterior`).
  - `planck_2018_h0: Scalar[cosmo.hubble_constant]`: $67.36 \pm 0.54\text{ km/s/Mpc}$ (`derived from planck_2018_base_lcdm_posterior`).
- **Theory & bridge:** `flat_flrw_free_ruler_std` with `desi_dr2_free_ruler_bridge` onto the three `bao.*` roles.
- **Scaling claim:** `desi_dr2_free_ruler_scaling` proves BAO ratios alone constrain only the product $H_0 \cdot r_d$.

### `std.cosmology.hubble_ladder`
- **Theory:** `flat_lcdm_hubble_network`, granting only `ontology.cold_dark_matter` and `regime.flat_lcdm_background`.
- **Bridges, each granting what its own records require:**
  - `lcdm_h0 -> cosmo.hubble_constant` — one bridge for both `planck_2018_h0` and `shoes_2022_h0`; grants the standard neutrino and BBN ontologies and the SH0ES calibration and low-$z$ premises.
  - `lcdm_rd -> cosmo.drag_horizon` — grants the standard neutrino and BBN ontologies.
  - `lcdm_bao -> bao.d_m_over_r_d, bao.d_h_over_r_d, bao.d_v_over_r_d` — grants `regime.template_near_fiducial`.
- Because grants are scoped to the bridge, `planck_vs_shoes_h0` evaluates only `lcdm_h0` and its ledger does not carry the BAO template regime.
- **Verified comparisons:**
  - `planck_vs_shoes_h0`: certified `conflict (certified_enclosure)` ($\chi^2 = 322624 / 13117 \approx 24.60 > 16$).
  - `desi_shoes_rd_honest`: certified `compared` witness across DESI DR2 BAO + SH0ES $H_0$ + Planck $r_d$ ($\chi^2_{\text{hi}} \approx 22.90 \le 25$).

## Atoms, Heat and Materials

### `std.atomic`
- **Records of $1/\alpha$ (role `atomic.fine_structure_alpha_inv`):**
  - `parker_2018_alpha_inv` (measurement, Cs recoil): $137.035999046(27)$.
  - `morel_2020_alpha_inv` (measurement, Rb recoil): $137.035999206(11)$.
  - `fan_2023_alpha_inv` (inference, electron $g-2$): $137.035999166(15)$, conditioned on `ontology.qed_electron_moment`.
  - `alpha_codata2022: Scalar[atomic.fine_structure_alpha]`: $7.2973525643(11) \times 10^{-3}$, `derived from` the three records above.
- **Theories:** `universal_alpha` (one `alpha_inv`) and `universal_alpha_qed`, which extends it and grants the QED premise.
- **Verified comparisons:**
  - `cs_vs_rb_recoil_alpha`: certified `conflict (certified_enclosure)`, $\chi^2_{\min} = 512/17 \approx 30.1$ ($5.49\sigma$).
  - `alpha_triad`: all three records conflict, and the minimal conflict core is the recoil pair.
  - `electron_moment_without_qed`: `blocked incompatible_conditioning`.
- **Variation of $\alpha$:**
  - `espresso_he0515_alpha: Scalar[atomic.alpha_ratio_espresso]`: $\Delta\alpha/\alpha = 1.3 \pm 1.3\text{ (stat)} \pm 0.4\text{ (bounded sys) ppm}$ at `he0515_absorber_redshift` $= 1.15$.
  - `filzinger_2023_alpha_drift: Scalar[atomic.alpha_drift]`: $(1.8 \pm 2.5) \times 10^{-19}\text{ /yr}$.
  - Reduction `alpha_drift_from_log_slope: (atomic.alpha_log_slope, cosmo.hubble_constant) -> atomic.alpha_drift`, $\dot\alpha/\alpha = -\zeta H_0$, granting `regime.alpha_log_slope_today`.
- **Frozen scope `std.atomic.alpha_variation_audit`:** blocks `espresso` and `clocks` (each `chi2 <= 9`) and the open phenomenon `oklo_natural_reactor`. A theory that bridges `atomic.alpha_log_slope` and `cosmo.hubble_constant` reaches the clock block through the reduction.

### `std.thermo`
- **Exact claims:** `stefan_boltzmann_lower` / `_upper` ($5.670374419 \times 10^{-8} < \sigma_{\text{SB}} < 5.670374420 \times 10^{-8}\text{ W/m}^2\text{/K}^4$), `radiation_constant_lower` / `_upper`, `molar_gas_constant_value`.
- **Heat engines** as functions of $r = T_{\text{cold}} / T_{\text{hot}}$: theories `carnot_engine`, `curzon_ahlborn_engine`, `super_carnot_engine`; condition `within_carnot`; `curzon_ahlborn_within_carnot` certifies $\eta_{\text{CA}} \le \eta_C$ and `super_carnot_refuted` is a `conflict (exact_witness)`.
- **Function:** `omega_gamma_of (T: K): Dimensionless` $= a_{\text{rad}} T^4 / (c^2 \rho_{c,100})$, used by the reduction `omega_gamma_from_tcmb: (cosmo.cmb_temperature) -> cosmo.omega_gamma` (grants `regime.blackbody_photon_gas`, `calibration.codata_2022`).

### `std.materials`
- **Electrical standards:** `von_klitzing_lower` / `_upper` ($R_K \approx 25812.80746\ \Omega$), `josephson_lower` / `_upper`, and the exact `quantum_metrology_triangle` ($K_J R_K e = 2$).
- **Circular calibration:** `mu_0_codata2022` is `derived from alpha_codata2022`, so `alpha_from_mu_0_is_circular` is `blocked circular_calibration`.
- **Quantum Hall universality:** `ribeiro_palau_2015_qhe` ($(-0.9 \pm 8.2) \times 10^{-11}$, graphene against GaAs) passes `universal_quantum_hall` and excludes a host correction of 1 to 10 parts in $10^9$.
- **Superconducting gap ratio (role `materials.bcs_gap_ratio`):** tunnelling records `giaever_megerle_1961_al`, `_sn`, `_pb` ($3.20 \pm 0.30$, $3.46 \pm 0.10$, $4.33 \pm 0.10$, each with a bounded tabulation offset). Theory `bcs_weak` predicts $2\pi e^{-\gamma} = 3.52775\ldots$ (`euler_gamma` is an adopted point value, bracketed by `euler_gamma_bracketed`); `bcs_strong_coupling` extends it with `tc_over_omega_ln`. `lead_vs_bcs_weak` is a conflict and `lead_vs_bcs_strong_coupling` passes.
- **Heat capacity (role `materials.diamond_cp_298k`):** `victor_1962_diamond_cp` ($6.117\text{ J/(mol K)}$). `classical_dulong_petit` ($3R$) conflicts; `debye_solid` extends it with `theta_D` and passes at $1860\text{ K}$ but conflicts at the low-temperature $2230\text{ K}$.
- **Functions:** `debye_heat_capacity (T: K) (theta: K): J/mol/K`, valid for $\Theta_D / T \ge 5$, with `debye_integrand`, `debye_tail`, `debye_integral`.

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
