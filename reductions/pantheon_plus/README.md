# Pantheon+ calibrator and shape reduction

The 21 coordinates consist of two marginal GLS estimates from the same
Pantheon+ release. The calibrator uses `m_b_corr - CEPH_DIST` for the 77
`IS_CALIBRATOR=1` light curves. The shape uses the 1,298 retained light curves
with `zHD > 0.01` after removing all light curves of each CID flagged by either
`IS_CALIBRATOR` or `USED_IN_SH0ES_HF`. Both fits use the respective principal
blocks of the symmetrized STAT+SYS covariance.

We follow the [released likelihood](https://github.com/PantheonPlusSH0ES/DataRelease/blob/c447f0fea703fcd0fff57de5000947b5ca81286b/Pantheon%2B_Data/5_COSMOLOGY/cosmosis_likelihoods/Pantheon%2BSH0ES_cosmosis_likelihood.py#L33-L113)
and associate table and covariance rows by position. The
[row identity audit](https://github.com/plumblang/hubble-tension/tree/3c8ec9450bfaf0f4460d22ff9b0ad4ff94466159/research/pantheon_axes)
finds evidence for a different order within equal-redshift groups.
An original keyed manifest or export record is still missing.
The [sensitivity calculation](https://github.com/plumblang/hubble-tension/tree/3c8ec9450bfaf0f4460d22ff9b0ad4ff94466159/research/pantheon_impact)
keeps that hypothesis separate. Reproducing the positional fit does
not identify the physical light curve attached to each covariance row.

Each bin assumes a constant residual relative to flat ΛCDM
with Ωₘ = 0.3 and H₀ = 70 km/s/Mpc. The reference uses `zHD` in the distance
integral and `zHEL` in the luminosity-distance prefactor. The 20 representative
redshifts use inverse diagonal covariance weights. The Hoyt reduction changes
61 retained magnitudes and keeps the row order, design, covariance and
calibrators fixed.

For each retained row the staged response is
`m_b_corr - mu_ref(zHD, zHEL) + mu_ref(z_bin, z_bin)`. The reference
uses the unrounded bin redshift. Each fitted magnitude is emitted
directly on the corresponding eight-place `z` coordinate from the
standard library. The calibrator fit retains its separate 19 mag offset.

The joint covariance propagates the calibrator–shape cross block through
both marginal GLS operators. A joint raw-row GLS with free calibrator and
bin intercepts would estimate different coordinates. The native replay
checks each marginal, and the independent verifier computes the cross row
against std. The native pin that would assume independence is refused.
The standard library retains the projected cross row for both magnitude
releases and exposes a native view of the compressed calibrator magnitude.

## Replay

Put the nominal magnitude table and STAT+SYS matrix from the [pinned
Pantheon+ release](https://github.com/PantheonPlusSH0ES/DataRelease/tree/c447f0fea703fcd0fff57de5000947b5ca81286b/Pantheon%2B_Data/4_DISTANCES_AND_COVAR)
and the corrected magnitude table from the [pinned Hoyt
release](https://github.com/tjhoyt/panplus_CorrectedLowZ/tree/59ccc4bbee7764094840477f5fee7b00d44ed645)
in one cache directory. Run these commands from the reduction directory.

```sh
python -m pip install numpy scipy astropy mpmath==1.3.0
python prepare.py /path/to/cache
plumb lock --check .
python verify.py /path/to/cache --plumb /path/to/plumb
```

Preparation checks the source hashes, applies the row masks in release
order, and stages the numerical arrays. It averages each covariance cell
with its transpose in binary64, following the study reduction. The
reference-distance shift uses 24-point Gauss–Legendre quadrature evaluated
with 45 decimal digits before rounding each reference modulus to binary64.
The releases of NumPy, Astropy and SciPy tested together were
2.5.5, 8.0.3 and 1.18.1, and separately 2.3.5, 7.2.0 and 1.16.3.
Both produced the same artifact hashes with Python 3.12 and mpmath 1.3.0.
The verifier checks row identities, coordinates, numerical inputs,
native expectations, the full emitted covariance matrices and minimum
χ² values, including the residual degrees of freedom.
