# Ising correlations

Research papers, formal proofs and reproducible calculations by [K. Hübner](https://orcid.org/0009-0001-6425-9527). Each paper has a directory and a versioned release.

## Recovering the Lee–Yang edge from high-field coefficients of the cubic Ising model

[Paper](lee-yang-edge/Paper/main.pdf) · [LaTeX](lee-yang-edge/Paper/main.tex) · [Lean 4](lee-yang-edge/Lean) · [Finite checks](lee-yang-edge/Checks) · [Release](https://github.com/huebner21/ising-correlations/releases/tag/lee-yang-edge-v1)

How much high-field information is needed to locate the closest singularity in complex magnetic field? Comparing two orders at the same rank fraction cancels a magnetic factor and improves the recovery bound as the critical point approaches. The paper also proves uniqueness of the optimizing coupling for rank fractions above one third.

[Reproduction instructions](lee-yang-edge/README.md) · [Proof scope and physical inputs](lee-yang-edge/Lean/README.md)

## The first non-Gaussian correction for four spins in the critical four-dimensional Ising model

[Paper](tetrahedral-4d/Paper/main.pdf) · [LaTeX](tetrahedral-4d/Paper/main.tex) · [Lean 4](tetrahedral-4d/Lean) · [Arithmetic checks](tetrahedral-4d/Checks) · [Release](https://github.com/huebner21/ising-correlations/releases/tag/tetrahedral-4d-v1)

In four dimensions the ratio tends to one for every separated shape under the subcritical estimates in Zahid’s preprint. The leading relative deficit is a shape-dependent coefficient divided by the logarithm of the separation scale. The coefficient is about 27 percent larger for a regular tetrahedron than for a square. Its sharp maximum and the two-sided stability bounds have an independent proof for the integral.

[Reproduction instructions](tetrahedral-4d/README.md) · [What Lean verifies](tetrahedral-4d/Lean/README.md)

## A tetrahedral extremum for four spins in the critical three-dimensional Ising model

[Hexagon](https://hexagonmath.org/2612.13352v1) · [Paper](tetrahedral-3d/paper/main.pdf) · [LaTeX](tetrahedral-3d/paper/main.tex) · [Lean 4](tetrahedral-3d/lean) · [Numerical supplement](tetrahedral-3d/numerical) · [Release](https://github.com/huebner21/ising-correlations/releases/tag/tetrahedral-3d-v1)

Which four points show the largest relative departure from Gaussian behavior? For the critical three-dimensional Ising scaling limit, the ratio of the four-spin correlation to the sum of its three pair products has a global minimum at a regular tetrahedron. Its conformal images are exactly the minimizers. In a plane, the vertices of an equilateral triangle together with its center give the same minimum.

The argument uses the conformal scaling theorem stated in [Huang's preprint](https://hexagonmath.org/2612.02399v2). It needs no numerical spectral data. The [Lean guide](tetrahedral-3d/lean/README.md) lists the verified parts, the hypotheses of the formal theorem and the steps that remain in the written proof.

Independently, the numerical calculation estimates the minimum at 0.68268. The interval **0.68267837 to 0.68267857** assumes that the spin dimension and the data for 17 families lie simultaneously in their quoted ranges. It has no assigned confidence level. The [reproduction guide](tetrahedral-3d/numerical/README.md) explains the interval computation and the separate comparison across 117 spectra.

### Reproduce this version

1. From the paper directory run pdflatex -no-shell-escape -halt-on-error main.tex twice. The diagrams and bibliography are in the source.
2. Follow the Lean guide with Lean and Mathlib 4.29.0. The dependency manifest and the axiom audit are included.
3. Follow the numerical guide with python-flint 0.9.0. Only the comparison across 117 spectra requires a separate data download.
4. To check the released files, run shasum -a 256 -c SHA256SUMS at the repository root.

[Licenses](LICENSE.md) · [Attribution and disclosure](NOTICE.md)
