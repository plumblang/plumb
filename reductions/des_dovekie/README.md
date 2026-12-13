# DES-Dovekie survey-split reduction

The release supplies 1,820 distance moduli and a packed STAT+SYS **precision**
matrix $W$. The design assigns the 197 legacy rows to six bins and the 1,623
DES rows to 16 bins using `IDSURVEY == 10` for DES. The response starts from
`MU` in mag and uses the same flat ΛCDM reference and 24-point quadrature as
the [Pantheon+ reduction](../pantheon_plus/README.md). The representative
redshifts use the diagonal of $W$ as weights. The DES-only view keeps the
last 16 coordinates of the joint result. It retains information from both
surveys and its covariance is the principal submatrix of the 22-bin
covariance.

The staged response $y$ is `MU - mu_ref(zHD, zHEL) + mu_ref(z_bin, z_bin)`.
The reference uses the unrounded bin redshift. Each fitted modulus is
emitted directly on the corresponding eight-place `z` coordinate from the
standard library.

$W$ denotes the entries of the released precision in mag⁻². For the
bin-adjusted response $y$ and the 0/1 bin design $X$,
the reduction states `noise gaussian(precision = released_precision)` directly
on $(y, X, W)$. Plumb certifies that $W$ is positive definite and minimizes
$(y - Xq)^T W (y - Xq)$ without inverting $W$.
The NPZ entries are binary32 and the staged response is binary64.
Preparation writes the original $W$ entries losslessly into FITS and each
response entry as the exact decimal expansion of its binary64 value. The
independent verifier whitens the response and design with a Cholesky factor of
$W$ and checks the native fit against an SVD solve and the std data.

## Replay

Put `DES-Dovekie_HD.csv` and `STAT+SYS.npz` from the [pinned data
release](https://github.com/des-science/DES-SN5YR/tree/c9a4fcafc4cbd19bd750dee47fc76194a45c181f/4_DISTANCES_COVMAT)
in the same cache directory. Follow the release's Hubble-diagram row order.
Run these commands from the reduction directory.

```sh
python -m pip install numpy scipy astropy mpmath==1.3.0
python prepare.py /path/to/cache
plumb lock --check .
python verify.py /path/to/cache --plumb /path/to/plumb
```

The releases of NumPy, Astropy and SciPy tested together were 2.5.5,
8.0.3 and 1.18.1, and separately 2.3.5, 7.2.0 and 1.16.3. Both produced
the same artifact hashes with Python 3.12 and mpmath 1.3.0. The verifier
also checks the row and bin identities, the DES-only view and the
expected refusal to reuse those observations. The study's cosmological
comparisons and its additional `MUERR` cut are separate from this reduction.
