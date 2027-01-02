# Lean companion to Recovering the Lee–Yang edge from high-field coefficients of the cubic Ising model

Version 1, 2 January 2027. Lean 4.24.0, mathlib commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7. For Theorem 1 see [EdgeWindow.Ray.theorem_one](EdgeRay.lean) and [the proof guide](Recovery.md). For Theorem 2 see [Edge.edge_recovery](EdgeMain.lean). Both are implications with explicit mathematical inputs. There is no Lean definition here of the infinite-volume cubic Ising model.

## Reproduction

In an environment with elan, run these commands from this folder. The first download of mathlib needs network access.

~~~sh
lake exe cache get
lake build
lake env lean -DwarningAsError=true Audit.lean
~~~

For this audit we used the pinned local toolchain and matching mathlib cache, with a clean output directory for the project. Each of the 22 proof modules and the aggregate import were compiled directly with the Lean executable and warnings as errors. We then compiled Audit.lean. See [the full output](axioms.txt). It lists 189 exported lemmas and theorems. Three private implementation lemmas also compiled. All dependencies found by the audit belong to the standard Lean set propext, Classical.choice and Quot.sound. There are no project axioms or admitted proofs. The audit checks the theorems as stated, including all their hypotheses. It makes no claim that those hypotheses follow from the physical Hamiltonian in Lean.

## Theorem 1

[Recovery.md](Recovery.md) maps the eight modules for the finite-order theorem to the paper. It lists the uniform inputs, explains how the two displacements are chosen and identifies which estimates on the zero measure are required.

## Theorem 2 and auxiliary results

1. [EdgeMoment](EdgeMoment.lean) treats the geometric kernel including atoms, double integration against the zero law, the deterministic moment envelope, the order selection and the limiting speed bound. [Detailed assumptions and changes of proof](Moments.md).
2. [EdgeScan](EdgeScan.lean) checks merging and collecting optional edges in an abstract scan, parity averaging and the two elementary weight identities. [EdgeForest](EdgeForest.lean) checks degree addition, the count for a component, binomial reindexing, convexity of the logarithm of a weighted exponential sum and preservation of convexity under pointwise limits.
3. [EdgeGeometry](EdgeGeometry.lean), [EdgeOptimizer](EdgeOptimizer.lean), [EdgeRate](EdgeRate.lean) and [EdgeSupport](EdgeSupport.lean) use a quantitative entropy inequality, a supporting line extracted from one-sided chords and the exact change of coordinates. They derive uniqueness, comparative statics, existence of supporting slopes and the squared gain estimate. The constant log 4 is dropped from the limiting pressure throughout.
4. [EdgeBridge](EdgeBridge.lean) bounds the pressure correction by applying the moment theorem to a supporting quadratic in log odds. [EdgeAngle](EdgeAngle.lean) treats the trigonometric approximation, finite-order error transfer and the square root. [EdgeMain](EdgeMain.lean) connects the positive packets and moments to a single explicit bound at the unshifted temperature. The result requires no input about regular variation.
5. [EdgeMotion](EdgeMotion.lean) derives strict displacement from the local finite motion inequality in the variable exp Q − 1. It also checks that the optimizer is fixed where the cost is flat to first order. [EdgeEnvelope](EdgeEnvelope.lean) derives the rate derivative and its Lipschitz bound, see [the explanation](Envelope.md).
6. [EdgeMomentThermal](EdgeMomentThermal.lean) derives the thermal and angular powers. [EdgeContact](EdgeContact.lean) converts a two-sided displacement bound into the two derivatives at contact. It excludes a fifth-order rate bound and a fourth-order displacement bound under the strict lower power and interior hypotheses. The deduction from a proposed Taylor polynomial and its vanishing coefficients on the flat side remains in the text.

## Further inputs to Theorem 2

* The zero measure, its physical support, the moment/field identities and the identification with Wang's coefficient distribution. The row data contain the actual compact probability space, ordered support, moment bound, resolvent bound and pair comparison. For each approximant one supplies differentiability, endpoint control and these data at interior points. The proof does not assert existence of the physical approximants. The exponent in the row lemma is an inequality input, not an assumed critical exponent.
* The physical replica identities, their simultaneous induction on field order across graphs and the infinite-volume stabilization that supplies the positive packets and their limit. The scan proof uses an abstract joining rule. It does not construct the component partition of a cubic torus.
* Wang's rate identity and attainment. The formal optimizer theorem takes any attained interior optimizer, without assuming uniqueness. Positivity of the gap, monotonicity of the edge, the critical location above one third, the external field, susceptibility and strict-motion estimates and applicability of the compact parameter margins are established or cited in the manuscript.
* In particular, the four high-level consequences are not automatically true for a collection of unrelated finite rows. The approximation hypotheses in the main theorem bind their derivatives and endpoints to the cost in the optimization.

The separate finite checks in the companion package use Python with assertions enabled.
