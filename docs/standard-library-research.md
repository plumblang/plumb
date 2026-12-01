# Cross-field standard-library research

## What the worked cases establish

Each row links to an executable case. Run `plumb check <file>` to inspect its findings and `plumb validate` to enforce its declared expectations. A fixed-point agreement, a reproduction of a published table, and an independent comparison answer different scientific questions.

| Field and worked case | Result | Boundary of the check |
| --- | --- | --- |
| [Astronomical photometry](../examples/astronomy/bolometry.plumb) | The IAU bolometric zero points turn the published 2008 solar-minimum irradiance endpoints into apparent magnitudes between −26.83224 and −26.83143. | The converted endpoints carry the uncertainty interpretation of the irradiance input. |
| [Atomic spectroscopy](../examples/atomic/spectroscopy.plumb) | Including the differential hyperfine shift brings the calculated hydrogen 4P, F=1 interval within 2.4 kHz of the measured split. | The fine-structure interval alone refers to a different observable. |
| [Galaxy clustering](../examples/cosmology/structure_growth.plumb) | Three eBOSS DR16 luminous-red-galaxy coordinates at z = 0.698 constrain expansion and structure growth at one fixed proposal using the released 3×3 covariance. | BAO and redshift-space distortions share galaxies. The consensus requires the original reconstruction and template assumptions. |
| [CMB thermometry](../examples/cosmology/temperature_scaling.plumb) | The adiabatic prediction at z = 2.0377 spans 8.27746–8.28093 K across the local reference interval, inside the absorber's reported 7.2–10.5 K. | Membership in the asymmetric excitation interval has no Gaussian significance attached to it. |
| [Primordial helium](../examples/cosmology/helium_response.plumb) | A 10 s lifetime increment reproduces the published local shift in helium abundance of about 0.0021. | Baryon density, weak-decay model and nuclear rates are fixed. A proton-counting measurement supplies a partial decay rate. |
| [Galileo clock redshift](../examples/gravity/weak_field.plumb) | The combined Galileo result tests a change in the potential-dependent clock shift while retaining the orbit and time-transfer fit. | A theory that changes the orbits would require a new joint analysis. |
| [Multimessenger propagation](../examples/gravity/multimessenger_timing.plumb) | Equal propagation speeds fit the measured 1.74 s photon delay. At 26 Mpc the example encloses the fractional speed difference between −3.106×10⁻¹⁵ and 6.689×10⁻¹⁶. | The calculation uses an observer-frame emission lag of 0–10 s and the reported timing interval. The distance is fixed for this scenario. |
| [Copper thermal expansion](../examples/materials/thermal_response.plumb) | A nominal 51 mm SRM 736 rod shortens by about 154 μm on cooling from 293 K to 80 K. Keeping its room-temperature coefficient fixed predicts about 181 μm. | The certificate's tabulation and spline share their data. The travel calculation omits fabrication and mounting errors. |
| [Quantum electrical metrology](../examples/metrology/electrical.plumb) | The Josephson array, Hall plateau and winding ratio reproduce a nominal 57.42201056256 μA. The published relative deviation is consistent with the nominal setting. | The devices share a frequency reference. Their comparison requires a quantized plateau and locked junctions. |
| [Orbital kinematics](../examples/orbital/binary_motion.plumb) | The ratio of Capella's velocity semi-amplitudes reproduces the printed B/A mass ratio 0.96653. Reversing the component labels fails. | Both amplitudes and the reported mass ratio come from one orbital fit. |
| [Charged-lepton universality](../examples/particle/lepton_universality.plumb) | The finite-mass tree-level prediction at equal couplings is 0.999270 against the ATLAS branching ratio 0.992 ± 0.013. | The likelihood approximation retains the ATLAS templates, tau decay properties and external branching fraction. |
| [Quantum foundations](../examples/quantum/bell_trials.plumb) | Delft recorded 196 wins in 245 trials. With the published setting-bias allowance the local-null tail bound is approximately 0.039110. | The aggregate replay grants the heralding, setting and trial-selection assumptions. The bound allows device memory. |
| [Combining correlated estimates](../examples/statistics/correlated_estimates.plumb) | The published teaching example gives weights 1.5 and −0.5, combined estimate 98 and variance 10. | Both estimates must target one mean and use a positive-definite joint covariance. |

## Gaps exposed by the cases

**A scalar with several bounded shifts can lose a certified conflict.** For the following comparison, each systematic can shift the prediction by at most one. At a prediction of ten, the smallest possible absolute residual is eight. The exact χ² range is therefore [64, 144]. The bounded-Gaussian checker returned [0, 144] and classified the case as `SystematicsLimited`. Replacing the two offsets with one bound of two recovered [64, 144]. Collapsing named offsets in a general measurement network would lose the correlations they carry into other observations.

```plumb
assumption stat.example: StatisticalModel
role probe.scalar

measurement observed: probe.scalar = 0 +- 1 {
  assuming stat.example
  bounded first: abs(delta) <= 1 along 1
  bounded second: abs(delta) <= 1 along 1
}

theory distant {
  predict probe.scalar = 10
}

compare impossible: observed ~ distant
  accept chi2 <= 25
  expect conflict declared_budget_exceeded
  by bounded_gaussian
```

**Roles specify dimensions but do not constrain the numeric domain of a rule input.** For example, changing both velocity semi-amplitudes in the Capella comparison control to negative numbers leaves their ratio positive. Asserting the Newtonian premise then allows the comparison. Likewise a fractional Hall plateau index produces a numerical resistance. Callers have to enforce the physical domain. A zero denominator in the W branching-ratio rule gave `NoApplicableChecker` or `OptimizerInconclusive` depending on the checker. A role-level domain attached to the actual inputs would distinguish misuse from a failed numerical search.

**Asymmetric summaries need a way to travel with their coordinates and interpretation.** The CO absorber supplies two different error bars at one redshift. An interval claim can use both published endpoints. Treating the central value as a Gaussian observation requires a likelihood the paper does not give. A future representation should carry the interval construction, redshift and fit lineage through a downstream comparison. A released likelihood or documented approximation would still be needed for a score.

**A model-side bound can affect the score and disappear from the bias list.** In the hydrogen example, compare the central prediction with the explicitly named ±300 Hz theory variation. The latter gives χ² from 441/1849 to 729/1849, as expected for a residual of 2400 Hz and a reported standard uncertainty of 4300 Hz. Its receipt lists only the measurement noise in `active_biases`. The model premise appears in the ledger. This matters for anyone reconstructing the score from the receipt.

**The Delft example needs a manual finite sum.** Table folds and bounded integer powers suffice for 245 trials. The library implementation breaks powers into chunks and declares its limit of 63 losses and 4096 trials. A checked finite-integer-range fold would remove the auxiliary digit table and make the supported domain easier to audit.

## Connected fields with concrete next cases

The ordering is a research judgment based on an existing consumer, an identifiable primary data product, and a check that could change a verdict.

| Priority | Missing capability and existing consumer | First check and what still has to be supplied |
| --- | --- | --- |
| 1 | **Neutrino scattering**. The particle–cosmology scope already declares an open CCFR trident obligation. | The published normalized cross section is 0.82 ± 0.28. A Standard Model unit-ratio check is feasible now. Applying a heavy-mediator contact formula to the existing 10 MeV candidate would need a finite-mass cross section and the experimental acceptance. [CCFR](https://doi.org/10.1103/PhysRevLett.66.3117) · [Altmannshofer et al., Eqs. 11 and 16](https://arxiv.org/pdf/1406.2332) |
| 2 | **Nuclear reaction rates and light-element abundances**. The existing deuterium role and the neutron-lifetime helium response have common BBN inputs. | Start from the LUNA deuterium capture data, then use a versioned external BBN response at fixed baryon density with the published rate uncertainty. A raw cross section alone cannot supply an abundance. [LUNA](https://doi.org/10.1038/s41586-020-2878-4) · [Pitrou et al.](https://arxiv.org/abs/1801.08023) |
| 3 | **Hadronic vacuum polarization**. The muon magnetic moment and electroweak running coupling use different integrals of the same cross-section spectrum. | Reproduce the CMD-3 two-pion contribution over 0.6–0.88 GeV. Match the radiative corrections, interpolation and season correlations before comparing a partial integral with a published benchmark. [CMD-3, §8 and Table 4](https://arxiv.org/abs/2302.08834) |
| 4 | **Radiation spectroscopy**. Thermodynamics and recombination currently consume a CMB temperature summary. | Reconstruct the FIRAS residual-spectrum calculation from the released bins and their correlations. Refitting a temperature and foreground changes the effective degrees of freedom. Reuse of FIRAS in the local temperature estimate also needs shared lineage. [FIRAS analysis](https://arxiv.org/abs/astro-ph/9605054) · [NASA data product](https://lambda.gsfc.nasa.gov/product/cobe/firas_monopole_get.html) |
| 5 | **Galaxy-scale lensing and dynamics**. Stellar kinematics and a metric slip parameter give gravity a second physical scale. | Start with the ESO 325-G004 joint lensing and dynamics result. Transporting it to a Solar System PPN role requires an explicit scale and environment hypothesis as well as stellar-orbit and mass-profile conditioning. [Collett et al.](https://arxiv.org/abs/1806.08300) |

Composition-dependent free fall and neutrino oscillations also have accessible null tests. MICROSCOPE compared Ti/Pt and flew a separate Pt/Pt control. Joining its result to a varying-constant model would need the composition and scalar charge of Earth as well as the test masses. Daya Bay's near/far disappearance measurement can test a no-disappearance null, while a precision spectral comparison needs the shared detector and reactor covariance. [MICROSCOPE](https://doi.org/10.1103/PhysRevLett.129.121102) · [Daya Bay](https://doi.org/10.1103/PhysRevLett.108.171803)

The eBOSS example supplies an initial structure-growth link. Combining the existing DESI DR2 BAO result with DESI full-shape growth summaries would require the cross-survey-release covariance. [eBOSS analysis](https://arxiv.org/abs/2007.08994) · [DESI joint analysis](https://arxiv.org/abs/2602.18761)

The multimessenger timing case already supplies one connection identified in the survey. A standard-siren distance would require the distance–inclination likelihood and its priors. The released Hubble-constant posterior already incorporates host information and would double-count evidence if treated as an independent GW distance. [GW170817 standard-siren release](https://dcc.ligo.org/LIGO-P1700296/public)
