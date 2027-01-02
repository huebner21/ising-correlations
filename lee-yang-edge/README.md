# Recovering the Lee–Yang edge from high-field coefficients of the cubic Ising model

K. Hübner · 2 January 2027 · Companion version 1

[Paper](Paper/main.pdf) · [pdfLaTeX source](Paper/main.tex) · [Lean project](Lean/README.md) · [Finite checks](Checks/README.md) · [Licenses](LICENSE.md)

The paper gives finite-order bounds for locating the Lee–Yang edge and analyzes the coupling selected by a variational formula. The statements concern the approach to criticality from the disordered phase. The error constants are theoretical. They do not give a new numerical value for the critical coupling.

For Theorem 1 see [the finite-order guide](Lean/Recovery.md) and [EdgeRay.lean](Lean/EdgeRay.lean). For Theorem 2 see [EdgeMain.lean](Lean/EdgeMain.lean). Both Lean results have explicit mathematical inputs. The construction of the physical Ising system and verification of the cited external results are outside this formalization.

Compile the article by running pdfLaTeX on main.tex twice from Paper. Use the instructions in the linked folders to rebuild the proofs and repeat the controls.

K. Hübner directed the project. OpenAI Codex was used extensively to develop arguments, search for prior work, draft and revise the text, implement Lean proofs and run internal checks. This manuscript is primarily AI-generated. Internal checks do not constitute independent peer review.
