# Estimating the tetrahedral minimum from numerical spectral data

31 December 2026. Run `python verify.py` with `python-flint==0.9.0`. The [standalone checker](verify.py) contains the data, the two sets of rational multipliers and all numerical assertions. [Output](verification.log) records the intervals. The archive calculation below is a separate sensitivity check.

## What to report

A defensible numerical estimate is **0.68268**. If the numerical spectral entries are reliable to the quoted precision, the first interval below is centered near 0.68267847. The corresponding relative loss against the Gaussian four-point function is about 31.73%. The shape theorem does not require these estimates.

[Rychkov, Simmons-Duffin and Zan, observation 3](https://arxiv.org/pdf/1612.02436#page=3) gave 0.683. [Spectra and Correlators in the 3d Ising CFT, Figure 10(b)](https://arxiv.org/pdf/2612.29505#page=23) explicitly gives 0.6827 at the two conjugate cross-ratios. That plot used [one conservative extremal spectrum](https://arxiv.org/pdf/2612.29505#page=21). I found no more precise printed value in the indexed papers I searched. The 17-family interval calculation uses the printed tables. A separate calculation below uses the full archive of 117 spectra.

| Inputs assumed to be simultaneously accurate | Conditional interval for the full ratio |
|---|---|
| 17 families, quoted last-digit uncertainties | (0.68267837, 0.68267857) |
| The same families, ten times those uncertainties | (0.6826778, 0.6826794) |
| Only the five lowest of the 17, ten times those uncertainties | (0.6826738, 0.6826842) |

The last test uses only the energy, stress tensor, second scalar, leading spin four and next spin two, plus the external spin dimension. The intervals constrain **every** completion obeying the stated hypotheses. They do not prove existence of a completion or provide statistical coverage. The principal uncontrolled uncertainty is the identification of the true lattice spectrum with the quoted numerical data. The test with ten times the widths is a sensitivity check. Even that test does not measure systematic error.

## Assumptions and prior work

Use the identical-scalar positive radial expansion in three dimensions. In addition to crossing symmetry assume the stated subset of primaries exists with dimensions and three-point magnitudes in the indicated ranges. We impose no completeness requirement on that subset. Data are from [Table 1](https://arxiv.org/pdf/2612.29505#page=5) for the external dimension and the spin-spin column of [Table 12](https://arxiv.org/pdf/2612.29505#page=68) for the retained primaries. [The explanation around (2.11)](https://arxiv.org/pdf/2612.29505#page=20) distinguishes conservative statistical estimates from the aggressive assumptions behind the lightest data. In particular these are **not rigorous physical input bounds**. No assumed exponents enter the shape proof.

The relevant mathematical background includes [Hogervorst and Rychkov, equations (3.6)–(3.9)](https://arxiv.org/pdf/1303.1111#page=13), [Xu's radial recurrence](https://doi.org/10.5281/zenodo.25558825), [Paulos and Zheng on bounding correlators](https://arxiv.org/abs/2107.01215) and [the bootstrap with OPE truncations](https://arxiv.org/abs/1711.09075). The use of dual inequalities to bound correlators has prior art. Here the calculation uses a finite list of off-axis crossing evaluations and keeps arbitrary positive omitted radial terms.

## Derivation

Write the reduced correlator in the symmetric channel as
\[
 H(R,t)=1+\sum a_{qj}R^q P_j(t),\qquad a_{qj}\ge0,
 \quad \rho=R e^{i\theta},\quad t=\cos\theta,\quad z=4\rho/(1+\rho)^2.
\]
Here \(P_j\) is the Legendre polynomial with \(P_j(1)=1\), \(j\) is even and \(q\ge j+1\) off the vacuum. This last assertion follows for spinning primaries from unitarity, and for scalars from the assumed \(p=2\Delta_\sigma>1\) and the Wick upper bound on the positive collinear expansion, which gives \(H(R,1)-1=O(R^p)\). Descendants increase spin by at most their level. The tetrahedral value is \(H(r,0)/3\) for \(r=2-\sqrt3\).

At level zero a retained family contributes \(\lambda^2(4R)^\Delta P_j(t)\). The square of the tensor factor in (2.11) cancels the leading coefficient \(2^{-j}\binom{2j}{j}\) of the Legendre polynomial when contracting the traceless projectors. For example the stress tensor radial coefficient is \(64\lambda^2\), consistent with \(16p^2/(c_T/c_B)\). Given a term with radial power \(E\) and angular polynomial \(P_j\), the numerator transported by \(2m\) levels is
\[
 E(1+2T_{2m})P_j+(t^2-1)T_{2m}' P_j'/m,
\]
where \(T_n\) is the Chebyshev polynomial. This is expansion of the radial Casimir in the reference above, divided by two. Project onto \(P_k\), sum the incoming contributions, and divide by \(i(2\Delta+2i-3)+[k(k+1)-\ell(\ell+1)]/2\) at total level \(2i\) of a primary of spin \(\ell\). The checker uses levels through 24. The 17-family central partial sum divided by three is 0.682679392788. The higher levels and all other primaries enter the error control below.

Write \(S\) for this partial sum including the identity, before division by three. For every selected \((R,t)\), crossing gives \(H(R,t)=h^p H(s,c)\), where
\[
 b=\sqrt{2R(1+t)},\quad s=(1+R-b)/(1+R+b),\quad
 c=\frac{(1-R)^2-2R(1-t)}{(1-R)^2+2R(1-t)},\quad
 h=\frac{4R}{1-2Rt+R^2}.
\]
These formulas follow by replacing \(z\) with \(1-z\). Define
\[
 F_{qj}(R,t)=(R/r)^q P_j(t)-h^p(s/r)^q P_j(c).
\]
For each sign \(e=\pm1\), choose the listed multipliers \(g_i\) satisfying \(\sum_i g_i F_{qj}(R_i,t_i)\ge e P_j(0)\) simultaneously for every allowed \((q,j)\). Then multiplying by omitted weights \(a_{qj}r^q\) and using crossing gives
\[
 3e Q_*\le e S(r,0)+\sum_i g_i\{h_i^p S(s_i,c_i)-S(R_i,t_i)\}.
\]
Absolute convergence follows from positivity at aligned angles and all radii strictly below one.

In `ROWS`, each triple encodes \((100R_i/r,40t_i,10^{12}g_i)\). The initial multipliers came from a discretized linear program. The independent interval checks cover the full continuum. For \(q\ge36\) the last term with positive multiplier and \(R/r=3/2,t=1\) dominates all others by \(|P_j|\le1\). For \(j+1\le q\le36\) the checker recursively subdivides intervals and controls interpolation error by the supremum of the second derivative times the squared interval length divided by eight. It uses ball arithmetic at 160 bits, including the external dimension range. The second evaluation of the same right side groups the terms by radial state. It uses the mean value theorem first in \(p\) and then in each \(q\) to avoid counting the same input variation independently at different angles. A direct, wider interval calculation provides a cross-check. The printed bounds use the grouped evaluation.

## Variation across the 117 numerical spectra

The finite-sum calculation can be reproduced with [ensemble.py](ensemble.py). Download zenodo_data.zip from [Chang et al., Zenodo 25297979](https://doi.org/10.5281/zenodo.25297979). Place it beside this file and run the following commands with python-flint 0.9.0. The archive is checked by SHA-256 before use. The scripts need no network access.

    python3 -B verify.py > verification.log
    python3 -B ensemble.py zenodo_data.zip > ensemble.csv 2> ensemble.log

The first command reproduces the continuous inequalities. The second takes the raw spectra in catalogue order, using the supplied external dimensions and absolute primal objective for the squared normalization of the external coefficient vector. For the unit-normalized stress tensor the coefficient magnitude is \(\Delta_\sigma|\lambda_B+\lambda_F|\). For the nonexternal spin–spin channel use components 2, 2 and 3, counting from one, for spin 0, spin 2 and even spins from 4 on. See [the conventions and Appendix A](https://arxiv.org/abs/2411.15300) and FORMAT.md in the archive. Retain every nonzero entry in that channel below the cutoff, including entries later flagged as potentially spurious. These are raw sums before any clustering or filtering.

For each family keep its levels with total radial energy \(q=\Delta+2k<12,16,20\), respectively. The paper uses the last of these three finite sums. The [row data](ensemble.csv) and [summary](ensemble.log) give the following results at cutoff 20.

| Input group | Count | Minimum | Median | Maximum |
|---|---:|---:|---:|---:|
| Order 22 conservative | 68 | 0.682678344 | 0.682678432 | 0.682678530 |
| Order 26 aggressive | 29 | 0.682678431 | 0.682678446 | 0.682678456 |
| Order 26 conservative, iteration limit | 20 | 0.682678433 | 0.682678446 | 0.682678455 |

The maximum absolute change from cutoff 16 to 20 is below \(5.23\times10^{-10}\). This comparison tests numerical stability. It gives no rigorous bound on further terms. The 97 runs terminating with primal and dual optimality give the same outer range as all 117 runs. Some of these spectra violate the narrow simultaneous input ranges of the first row in Section 5, so their finite sums need not fall in that row.

The runs solve optimization problems at selected parameters. They are neither independent physical samples nor draws from a probability distribution for the true model. [Table 1 and §2.3.3 of the source](https://arxiv.org/pdf/2612.29505#page=20) distinguish parameter ranges from statistical variation and discuss unresolved systematic errors. No probability of coverage is attached to either the observed variation or the conditional intervals. The numerical estimates do not enter the proof.
