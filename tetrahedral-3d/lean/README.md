# Lean companion to A tetrahedral extremum for four spins in the critical three-dimensional Ising model

K. Hübner · [ORCID](https://orcid.org/0009-0001-6425-9527)

## Reproduction

Use Lean 4.29.0 and Mathlib v4.29.0. Starting in this directory with elan installed, run

    lake exe cache get
    lake build
    lake env lean Audit.lean

The manifest pins Mathlib to 8a178386ffc0f5fef0b77738bb5449d50efeea95. Local verification used the Lean 4.29.0 compiler with that revision already cached. All six modules were rebuilt in a new directory using lean -o with the dependency libraries in LEAN_PATH, then Audit.lean was run. The [17 audit lines](axioms.txt) list only propext, Classical.choice and Quot.sound. No placeholders, custom axioms or native_decide were used. A network installation of dependencies was not tested.

## What to inspect

* **Tetrahedron.at_points** in [Tetrahedron.lean](Tetrahedron.lean) is the top-level conditional theorem. Translate the first point to zero. At three other nonzero, distinct vectors the ratio is at least f(1,1,1)/3. Equality holds if and only if the three inverted points form an equilateral triangle.
* **TetraGeometry.feasible** in [TetraGeometry.lean](TetraGeometry.lean) derives the triangle domain from distance inversion. The proof works in any real inner product space.
* [TetraFold.lean](TetraFold.lean) proves nonnegative Gibbs moments for a finite graph of reflection orbits, with a mask for the mirrors and the full exponential weight. It also handles positive packets of marked coordinates, including smearing. See the [finite proof notes](fold-sections.md).
* [TetraRectangle.lean](TetraRectangle.lean) derives convergence of the normalized mixed difference from shrinking rectangles and derivative continuity. Its theorem recovered is a way to discharge a hypothesis of [TetraBridge.lean](TetraBridge.lean), using the three physical limits. The top-level theorem takes their recovered representation as input.
* [TetraShape.lean](TetraShape.lean) proves the Hessian comparison, admissibility of the averaging segments, minimum, and uniqueness including degenerate triangles. See [the shape notes](shape-sections.md).
* **Tetrahedron.planar_control** separately checks the inequality and equality case for the square of the known planar ratio, expressed as (a⁴+b⁴+c⁴)/(2(ab+bc+ca)²) for positive a,b,c. The planar spin formula itself is external.

## Scope

Read TetraBridge.Data and TetraBridge.Recovered for the exact assumptions. The compiler does not construct an infinite-volume Ising measure, identify a physical lattice box with the orbit graph, prove the existence of the conformal scaling limit, or realize all required shrinking rectangles by lattice approximations. It does not derive analytic regularity, the Griffiths input or the strict deficit assumption from the Hamiltonian. Those steps are in the mathematical argument or the cited literature. Checking axioms does not eliminate hypotheses in the statement.

The formal companion covers the upper comparison for the deficit and the characterization of equality. The sharp comparison with the smallest pairing, the half bound and the numerical supplement are outside this formalization.

K. Hübner directed the project. OpenAI Codex was used extensively to develop arguments, search for prior work, draft and revise the text, implement Lean proofs and run internal checks. This manuscript is primarily AI-generated. Internal checks do not constitute independent peer review.
