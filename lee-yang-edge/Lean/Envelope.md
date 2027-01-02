# Envelope derivative in Lean

[EdgeEnvelope.lean](EdgeEnvelope.lean) imports only [EdgeRate.lean](EdgeRate.lean). It covers the last analytical step of the main proof in the section on the gain from changing temperature.

* `Edge.Envelope Q I p` assumes that `Edge.pressure Q` is convex on positive temperature coordinates and that `p q` is an attained interior maximizer of the variational problem for every \(1/3<q<1\). The fields `value` and `upper` express the variational identity and the upper bound against every competitor. The Lean pressure omits the harmless additive constant \(\log 4\).
* `Envelope.optimum` passes to the convex formulation, then `Envelope.shift_bound` and `Envelope.continuous` give a quantitative bound and continuity using `Optimal.lipschitz`.
* Subtracting \(6(X(q)-q V(q))\) from the rate leaves a supremum of affine functions of \(q\). Here \(V(q)=\log(q/(1-q))\). The two optimizer evaluations in `Envelope.slope_bounds` give a sandwich for the difference quotient from either side. The squeeze theorem and the derivative of the subtracted term give `Envelope.derivative`,
  \[
   I'(q)=6\left(\log\frac{p(q)}{1-p(q)}-\log\frac q{1-q}\right).
  \]
  The proof assumes no derivative of the optimizer or the edge.
* `Envelope.derivative_bound` proves that on every closed interval \([a,b]\subset(1/3,1)\), a Lipschitz constant for \(I'\) is
  \[
   6\left[\left(\frac1{p(a)}+\frac1{1-p(b)}\right)\frac6{6a-2}
       +\frac1a+\frac1{1-b}\right].
  \]

This module does not construct an Ising model, identify the coefficient rate, or prove that the maximum is attained for the physical pressure. It formalizes the implications from the stated real-variable hypotheses. There are no custom axioms or admitted proofs.
