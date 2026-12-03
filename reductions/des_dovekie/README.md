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

Plumb's GLS takes covariance. In numerical magnitude coordinates, $W$
denotes the entries of the released precision in mag⁻². For the centered
response $y$ and bin design $X$, preparation stages $Wy$, $WX$, and covariance
$W$. The transformed response and covariance are expressed in mag and mag².
After Plumb certifies
that $W$ is positive definite, the exact identity

$$
(Wy - WXq)^T W^{-1}(Wy - WXq) = (y - Xq)^T W(y - Xq)
$$

preserves the estimator, covariance, minimum χ² and degrees of freedom.
The NPZ entries are binary32 and the staged response is binary64.
Preparation multiplies these values as exact dyadic rationals and writes
the original $W$ entries losslessly into FITS. The independent verifier
whitens the original response and design with a Cholesky factor of $W$ and
checks the native fit against an SVD solve and the std data.

## Replay

Put `DES-Dovekie_HD.csv` and `STAT+SYS.npz` from the [pinned data
release](https://github.com/des-science/DES-SN5YR/tree/c9a4fcafc4cbd19bd750dee47fc76194a45c181f/4_DISTANCES_COVMAT)
in the same cache directory. Follow the release's Hubble-diagram row order.
Run these commands from the reduction directory.

```sh
python prepare.py /path/to/cache
plumb lock --check .
python verify.py /path/to/cache --plumb /path/to/plumb
```

The checked replay used NumPy 2.5.5, Astropy 8.0.3, SciPy 1.18.1 and a
release build of Plumb. The study's cosmological comparisons and its
additional `MUERR` cut are separate from this reduction.
