# The shape proof in Lean

[TetraShape.lean](TetraShape.lean) gives a conditional theorem about a real function of three positive variables. For \(p>0\), let \(L(x)=x^{-1/p}\). Whenever \(L(x),L(y),L(z)\) are the sides of a triangle, possibly collinear, the conclusion of **TetraShape.tetrahedral_minimum** is
\[
  \frac{f(1,1,1)}3\le\frac{f(x,y,z)}{x+y+z},
  \qquad\text{with equality precisely when }x=y=z .
\]
The three variables stand for the three opposite pair products. No numerical decay power or minimum value enters the proof.

## What Lean checks

* **hessian_nonneg** proves the weighted sum-of-squares argument for a symmetric matrix from three row equations and three off-diagonal signs. **convexLine** deduces convexity from second derivatives only along a segment whose open part stays feasible.
* **powerLength**, **swap_strict** and **axis_strict** check the decreasing power transformation and the admissibility of the two kinds of segments. With \(x\ge y\ge z\) and sum three, **swap_average** bounds the value below by the value with the last two entries averaged. The proof allows a collinear endpoint.
* **axis_stationary** uses a linear first derivative at the center and cyclic symmetry. **axis_min** and **min_chamber** give the weak minimum. **deficit_center** propagates the strict deficit from any supplied ordered normalized witness.
* **strict_axis** proves uniqueness on \(t\mapsto (1+2t,1-t,1-t)\) by the real analytic identity theorem and the lower bound \(1+2t\). **minimum_iff** extends it to the sorted chamber. **tetrahedral_minimum** performs the positive rescaling and all permutations for arbitrary feasible triples.
* **row_zero** differentiates constancy of a gradient component along a scaling ray. **jets_of_mixed** combines this for all three rows with the chain rule for a common symmetric matrix field and three mixed signs.

## What must be supplied

**Inputs** and **Homogeneous** make the hypotheses explicit. The function is symmetric and homogeneous of degree one, differentiable at the center with the stated directional derivatives, continuous along each closed swap segment and real analytic on the open isosceles axis. The axis has the Griffiths lower bound, and at least one normalized ordered triple has \(f<3\). **Jets** specifies the ordinary affine-line derivatives and a symmetric Hessian expansion with the Euler row equations and mixed signs. One can supply this via **SecondOrder** and **Mixed**, which assume the scale invariance of first derivatives, the corresponding directional derivative formulas, and the mixed signs separately. The length conditions in **Inputs** follow from **powerLength**. The symmetry and homogeneity conventions can be imposed off the feasible cone by extending the function by zero there.

The identification of these data with the physical scaling limit, the passage from a spatial quartet to its triple, and the analytic chain rules for that particular field remain mathematical inputs. The argument in Lean begins after those identifications. It uses mathlib's one-variable convexity and real analytic identity theorems.
 
## Linking the two arguments

[TetraBridge.lean](TetraBridge.lean) imports the two companion modules. **TetraBridge.from_folded_limits** deduces the same ratio statement from **TetraBridge.Data**. In this version the three signs are proved via **TetraFold.mixed_limit** from assumed representations of the corresponding derivatives as normalized iterated limits of finite nonnegative folded experiments. The assumptions include existence and identification of the limits. The module does not construct those sequences for spatial Ising correlations. It checks the inference from any such family of witnesses.
