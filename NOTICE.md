# Ising correlations

Copyright © 2026–2027 K. Hübner · [ORCID](https://orcid.org/0009-0001-6425-9527)

## A tetrahedral extremum for four spins in the critical three-dimensional Ising model

K. Hübner directed the project. OpenAI Codex was used extensively to develop arguments, search for prior work, draft and revise the text, implement Lean proofs and run internal checks. This manuscript is primarily AI-generated. Internal checks do not constitute independent peer review.

The [Lean guide](tetrahedral-3d/lean/README.md) describes the scope of formal verification. The original source includes no third-party library code. The Lean dependency manifest identifies packages obtained separately.

The numerical checker uses the spin dimension and entries for 17 families from C.-H. Chang et al., [Spectra and Correlators in the 3d Ising CFT](https://arxiv.org/abs/2612.29505), Tables 1 and 12. The input ranges are encoded for interval arithmetic. The numerical results across 117 spectra are derived from C.-H. Chang et al., [Extremal spectra of 3d Ising CFT from the Sigma-Epsilon-T system](https://doi.org/10.5281/zenodo.25297979), licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The [supplement](tetrahedral-3d/numerical/README.md) explains the selection, normalization and finite sums. The archive is obtained from the authors' deposit and is not included.

## The first non-Gaussian correction for four spins in the critical four-dimensional Ising model

K. Hübner directed the project. OpenAI Codex was used extensively to develop arguments, search for prior work, draft and revise the text, implement Lean proofs and run internal checks. This manuscript is primarily AI-generated. Internal checks do not constitute independent peer review.

[TetraGeometry.lean](tetrahedral-4d/Lean/TetraGeometry.lean) is reused from K. Hübner's [three-dimensional companion](https://github.com/huebner21/ising-correlations/releases/tag/tetrahedral-3d-v1), Apache License 2.0. The figure adapts two of the author's drawings in that manuscript, CC BY 4.0, and adds a square and four-dimensional coefficients.

The [formal guide](tetrahedral-4d/Lean/README.md) gives the verification scope. Lean and mathlib are dependencies distributed separately. The optional special-function check requires python-flint 0.9.0. All numbers in the four-dimensional calculation are computed from the displayed formulas. No external numerical data or third-party source trees are bundled.

## Recovering the Lee–Yang edge from high-field coefficients of the cubic Ising model

K. Hübner, *Recovering the Lee–Yang edge from high-field coefficients of the cubic Ising model*, 2027. [ORCID](https://orcid.org/0009-0001-6425-9527).

K. Hübner directed the project. OpenAI Codex was used extensively to develop arguments, search for prior work, draft and revise the text, implement Lean proofs and run internal checks. This manuscript is primarily AI-generated. Internal checks do not constitute independent peer review.

The bibliography in the manuscript credits the mathematical inputs. The Lean project and Python checks were prepared for this article. The project includes build metadata for Lean, mathlib and its dependencies. The dependency sources and binaries are installed separately and retain their upstream terms. No external coefficient dataset is required by the two checks.
