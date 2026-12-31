# Ising correlations

Research papers, formal proofs and reproducible calculations by [K. Hübner](https://orcid.org/0009-0001-6425-9527). Each paper has a directory and a versioned release.

## A tetrahedral extremum for four spins in the critical three-dimensional Ising model

[Paper](tetrahedral-3d/paper/main.pdf) · [LaTeX](tetrahedral-3d/paper/main.tex) · [Lean 4](tetrahedral-3d/lean) · [Numerical supplement](tetrahedral-3d/numerical) · [Release](https://github.com/huebner21/ising-correlations/releases/tag/tetrahedral-3d-v1)

Which four points show the largest relative departure from Gaussian behavior? For the critical three-dimensional Ising scaling limit, the ratio of the four-spin correlation to the sum of its three pair products has a global minimum at a regular tetrahedron. Its conformal images are exactly the minimizers. In a plane, the vertices of an equilateral triangle together with its center give the same minimum.

The argument uses the conformal scaling theorem stated in [Huang's preprint](https://hexagonmath.org/2612.02399v2). It needs no numerical spectral data. The [Lean guide](tetrahedral-3d/lean/README.md) lists the verified parts, the hypotheses of the formal theorem and the steps that remain in the written proof.

Independently, the numerical calculation estimates the minimum at 0.68268. The interval **0.68267837 to 0.68267857** assumes that the spin dimension and the data for 17 families lie simultaneously in their quoted ranges. It has no assigned confidence level. The [reproduction guide](tetrahedral-3d/numerical/README.md) explains the interval computation and the separate comparison across 117 spectra.

### Reproduce this version

1. From the paper directory run pdflatex -no-shell-escape -halt-on-error main.tex twice. The diagrams and bibliography are in the source.
2. Follow the Lean guide with Lean and Mathlib 4.29.0. The dependency manifest and the axiom audit are included.
3. Follow the numerical guide with python-flint 0.9.0. Only the comparison across 117 spectra requires a separate data download.
4. To check the released files, run shasum -a 256 -c SHA256SUMS at the repository root.

[Licenses](LICENSE.md) · [Attribution and disclosure](NOTICE.md)
