# R22 Cepheid calibration of Type Ia absolute magnitude

Removing the 277 Hubble-flow equations from the SH0ES release gives
$M_B=-19.25180737\pm0.02924182$ mag. The 3,215 retained equations include the
geometric anchors, Cepheids, calibration constraints and 77 calibrator light
curves. The fit retains all 46 identifiable coefficients and uses the principal
3,215 × 3,215 covariance, marginalizing the discarded observations. Its minimum
χ² is 3313.09184 for 3169 degrees of freedom. The standard-library value and
variance are rounded from this fit. [Riess et al., Eq. 6](https://arxiv.org/abs/2112.04510v3)

| Fit | Source rows (zero-based) | Output |
| --- | --- | --- |
| [Calibrator](calibrator.plumb) | 0–3214, parameter columns 0–45 | $M_B=q_{42}$, variance 0.00085508396271 mag² |
| [Full ladder](full.plumb) | 0–3491, parameter columns 0–46 | $M_B=-19.25291711$ mag and $M_B-5\log_{10}H_0=-28.57080474$ mag with joint covariance |
| [Independent MW anchor](stacked.plumb) | Fit rows 3207–3208, then pin their common Cepheid zero point into the other 3490 equations | Reproduces the full fit. The same pin reproduces the calibrator-only fit on its other 3,213 equations. Add the anchor’s χ² and one degree of freedom to each downstream report to recover the corresponding direct fit. |

The full fit gives $H_0=73.04282$ km/s/Mpc with formal linearized uncertainty
1.00715 km/s/Mpc. Its flow coordinates assume $q_0=-0.55, j_0=1$. The
external scatter across analysis variants is outside the supplied covariance.
The calibration-only likelihood has no flow-cosmography premise. Survey
photometric calibration may still correlate it with other supernova data.

## Replay

Download the three files matching `all{y,l,c}_shoes_ceph_topantheonwt6.0_112221.fits`
from the [pinned SH0ES release](https://github.com/PantheonPlusSH0ES/DataRelease/tree/c447f0fea703fcd0fff57de5000947b5ca81286b/SH0ES_Data)
into one directory. Use the actual Git LFS object for the covariance. The
Plumb Hubble study's [pinned downloader](https://github.com/plumblang/hubble-tension/blob/f7a324e/scripts/fetch_upstream.py)
also retrieves these files.

The checked replay used Astropy 8.0.3, NumPy 2.5.5 and SciPy 1.18.1.
From this directory, run

```sh
python prepare.py /path/to/release
python verify.py --plumb /path/to/plumb
plumb check calibrator.plumb --out /path/to/new/receipt-directory
```

Preparation verifies all three source hashes and preserves the original FITS
bytes for the full fit. For the calibration and anchor fits it selects exact
rows and columns. It checks that the MW-to-remainder covariance vanishes and
that the removed Hubble coefficient occurs only in the discarded flow rows.
Source indices identify equations in release order. The FITS images supply
no per-supernova object manifest. Verification checks the supplied lock,
the mean, covariance, residual and degrees of freedom against a separately
whitened SVD solution, and the standard-library calibration summary against
the native enclosure. It also checks the full-fit joint covariance and both
full-fit marginals against their std artifacts. The staged control refuses
a second use of its MW rows.
