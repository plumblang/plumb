# H0DN V00 distance-network reduction

This replay reproduces the numerical rank-183 baseline fit in Table 4 of
[H0DN Collaboration, A&A 708, A166 (2026)](https://eprints.whiterose.ac.uk/id/eprint/240623/1/aa57993-25.pdf#page=10).
The released equation builder supplies 255 magnitude equations and 64
coefficients in its original row and column order. The fit uses the released
calibration covariance and the compressed SN Ia and SBF flow intercepts at
`q₀ = −0.55` and `j₀ = 1`. The emitted coordinates are `5 log₁₀ H₀`
(with H₀ in km/s/Mpc) and `M_B`, in that order.

The integer range basis has 183 columns. The first two sum the R22 rows by
the LMC and MW anchors. The next 37 sum by host. The remaining 144 retain the
other equations individually. The other 72 directions are host–anchor
rectangles. In the basis relative to M101 and NGC 4258, 65 data contrasts are
nonzero and the largest has magnitude 0.151 mag. The covariance is compatible
with this range to within the declared entrywise bound of 10⁻¹⁷
mag². That allowance covers rounding in the assembled covariance and gives
the data contrasts no extra uncertainty.

The full singular model fails its support check because of the data contrasts.
The V00 factor explicitly uses the marginal experiment on the retained
coordinates, matching the covariance pseudoinverse in the release. The
retained fit gives χ² of 117.559681682112 on 119 degrees of freedom.
The certified interval midpoints are H₀ = 73.498753643607 km/s/Mpc and
M_B = −19.251823407377 mag. The largest midpoint covariance difference
from the rounded standard-library matrix is 3.74 × 10⁻¹⁵ mag². The double-use
check refuses a pin that combines this marginal with its own input data.

## Replay

Unpack the [pinned H0DN release](https://github.com/StefCas789/H0DN/tree/cc0a4b9f36e65470d514f254a3c5cffa463fbd94)
as `H0DN-cc0a4b9f36e65470d514f254a3c5cffa463fbd94` under the cache directory.
Run from this reduction directory with Python, NumPy, pandas, SciPy, and
Astropy installed.

```sh
python prepare.py /path/to/cache
plumb lock --check .
python verify.py /path/to/cache --plumb /path/to/release/plumb
```

Preparation verifies the source hashes and stages the assembled response,
design, covariance, and integer basis. It uses the two pinned flow intercepts
as inputs and stops the release program before the network solve. The verifier
recomputes the flow intercepts, checks the staged arrays and rectangle
contrasts, and solves the network independently by SVD and by projected
Cholesky whitening. It compares both coordinates, all four covariance
entries, and the minimum χ² against the native enclosure and checks the
rounded joint marginal against the standard library.
