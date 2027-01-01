# Formal companion to the four-spin paper

Lean 4.29.0, mathlib revision 8a178386ffc0f5fef0b77738bb5449d50efeea95. From this directory use the toolchain selected by lean-toolchain and run

    lake exe cache get
    lake build
    lake env lean Audit.lean

The manifest pins the dependencies. For the private verification each original module was compiled from source with the specified Lean executable and a prebuilt mathlib dependency tree. An empty module output directory and warnings as errors were used. A second check after a comment edit covered the touched file and audit. The saved [axiom report](axioms.txt) covers 77 public results. Each uses only the standard propext, Classical.choice and Quot.sound. No external Ising package or new axiom is imported. A fresh network installation was not tested.

## What has been proved in Lean

| Location in the paper | Files and content |
|---|---|
| Section 5.2 | [FourIteration](FourIteration.lean) checks induction at offsets i+40k, negligibility of the last power, the asymptotic squeeze for the window and the uniform comparison for admissible terminals. The probabilistic inequalities are hypotheses. |
| Section 5.3 | [FourLimit](FourLimit.lean) handles the product of scalar limits, finite weighted sums over changing sets, passage to a limit with a tail and cancellation of amplitudes in the Wick quotient. The two spatial limits, the charge estimates and the tail bound enter as hypotheses. |
| Section 6.1 | [TetraGeometry](TetraGeometry.lean) and [FourPoints](FourPoints.lean) prove the inversion identity, the common scaling of opposite products and the resulting equality criterion. A regular quartet in Euclidean four-space attains equality. |
| Sections 6.1 and 6.2 | [FourShape](FourShape.lean) constructs the actual two-dimensional Lebesgue integral, proves integrability on the simplex, symmetry under cyclic rotations, scale invariance, positivity, strict maximality and the equality condition. |
| Section 6.2 | [FourStability](FourStability.lean) proves both weighted variance estimates. [FourMass](FourMass.lean) proves the reciprocal map is a simplex involution and verifies the derivative, determinant, change of variables and mass 1/2. [FourIntegrated](FourIntegrated.lean) integrates the bounds. **FourError.stability** in [FourError](FourError.lean) plugs in the proved mass, giving the factor 1/18 for any positive lower and upper bounds on the three parameters. |
| Section 6.3 | [FourValue](FourValue.lean) gives the chart, Jacobian, Fubini, integration and symmetry for the one-dimensional logarithmic integral. **FourError.error** bounds the truncation error for every N between zero and (8/27)·4⁻ᴺ. |

The most direct entry points are FourPoints.at_points, FourPoints.regular_attains, FourError.stability, FourValue.value, FourError.error, FourIteration.window, FourIteration.pinned and FourLimit.normalization. [FourSpin](FourSpin.lean) imports every module.

## Scope

The formal geometry begins at the simplex integral. Inversion of the four-dimensional integration measure and Gaussian parameter integration remain written proofs. The conversion to the Clausen function, evaluation of each beta integral, and arithmetic of the finite sums are outside Lean. [Checks](../Checks/value.py) reproduces the decimals using rational arithmetic.

The companion does not construct infinite-volume spin or current laws, prove the annulus and marked-current estimates, or carry out the spatial Fourier and Riemann limits. It does not import, compile or certify the external project of Zahid. These distinctions apply even if every axiom report is clean.
