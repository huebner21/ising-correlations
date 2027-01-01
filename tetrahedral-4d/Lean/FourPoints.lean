import FourShape
import TetraGeometry
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Opposite products at four separated points

Start with the inverted triangle simplex coefficient. Inversion of the
original four-dimensional Lebesgue integral is outside this module.
-/

noncomputable section
namespace FourPoints
open FourShape

/-- Reciprocal squared products of opposite distances, in cyclic order. -/
def ratio {M : Type*} [MetricSpace M] (a b c d : M) : ℝ :=
  coefficient ((dist b c * dist a d)^2)⁻¹ ((dist c a * dist b d)^2)⁻¹
    ((dist a b * dist c d)^2)⁻¹

/-- After reduction to pair products the inequality only uses positivity. -/
theorem metric_maximum {M : Type*} [MetricSpace M] {a b c d : M}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    ratio a b c d ≤ coefficient 1 1 1 ∧
      (ratio a b c d = coefficient 1 1 1 ↔
        dist b c * dist a d = dist c a * dist b d ∧
        dist c a * dist b d = dist a b * dist c d) := by
  simpa only [ratio, div_one] using opposite_products
    (mul_pos (dist_pos.mpr hbc) (dist_pos.mpr had))
    (mul_pos (dist_pos.mpr hca) (dist_pos.mpr hbd))
    (mul_pos (dist_pos.mpr hab) (dist_pos.mpr hcd)) zero_lt_one

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Side opposite the first vertex is the distance between the second
and the third vertices after translating d to zero and inverting. -/
def side (b c d : V) : ℝ :=
  dist (TetraGeometry.invert (b-d)) (TetraGeometry.invert (c-d))

def invertedCoefficient (a b c d : V) : ℝ :=
  coefficient ((side b c d)^2)⁻¹ ((side c a d)^2)⁻¹ ((side a b d)^2)⁻¹

private theorem product_eq {b c d : V} (hbd : b ≠ d) (hcd : c ≠ d) :
    side b c d * (dist b d * dist c d) = dist b c := by
  have h := TetraGeometry.inversion (sub_ne_zero.mpr hbd) (sub_ne_zero.mpr hcd)
  rw [dist_eq_norm (b-d) (c-d), sub_sub_sub_cancel_right] at h
  simpa only [side, dist_eq_norm] using h

/-- All three side lengths acquire the same factor when expressed through
the opposite products. Homogeneity removes it from the quotient. -/
theorem inverted_eq_ratio {a b c d : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    invertedCoefficient a b c d = ratio a b c d := by
  have ad := dist_pos.mpr had
  have bd := dist_pos.mpr hbd
  have cd := dist_pos.mpr hcd
  let t := dist a d * dist b d * dist c d
  have ht : 0 < t := by unfold t; positivity
  have ea : side b c d * t = dist b c * dist a d := by
    rw [← product_eq hbd hcd]
    unfold t
    ring
  have eb : side c a d * t = dist c a * dist b d := by
    rw [← product_eq hcd had]
    unfold t
    ring
  have ec : side a b d * t = dist a b * dist c d := by
    rw [← product_eq had hbd]
    unfold t
    ring
  have scale {u v : ℝ} (h : u*t = v) : (u^2)⁻¹ = t^2 * (v^2)⁻¹ := by
    rw [← h, mul_pow u t, mul_inv (u^2) (t^2), mul_left_comm (t^2),
      mul_inv_cancel₀ (pow_ne_zero 2 ht.ne'), mul_one]
  unfold invertedCoefficient ratio
  rw [scale ea, scale eb, scale ec]
  exact coefficient_scale (pow_pos ht 2)
    (inv_pos.mpr (pow_pos (mul_pos (dist_pos.mpr hbc) ad) 2))
    (inv_pos.mpr (pow_pos (mul_pos (dist_pos.mpr hca) bd) 2))
    (inv_pos.mpr (pow_pos (mul_pos (dist_pos.mpr hab) cd) 2))

/-- The simplex coefficient for the inverted triangle has its maximum
exactly at equal opposite products. This includes collinear configurations. -/
theorem at_points {a b c d : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (had : a ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    invertedCoefficient a b c d ≤ coefficient 1 1 1 ∧
      (invertedCoefficient a b c d = coefficient 1 1 1 ↔
        dist b c * dist a d = dist c a * dist b d ∧
        dist c a * dist b d = dist a b * dist c d) := by
  rw [inverted_eq_ratio hab hbc hca had hbd hcd]
  exact metric_maximum hab hbc hca had hbd hcd

/-- The four coordinate basis vectors form a regular tetrahedron in ℝ⁴. -/
def vertex (i : Fin 4) : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single i 1

theorem regular_dist {i j : Fin 4} (h : i ≠ j) :
    dist (vertex i) (vertex j) = Real.sqrt 2 := by
  rw [← sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
    dist_eq_norm, norm_sub_sq_real]
  unfold vertex
  erw [EuclideanSpace.inner_single_left i (1 : ℝ) (EuclideanSpace.single j 1)]
  norm_num [EuclideanSpace.single, PiLp.single_apply, h, h.symm]

theorem vertex_ne {i j : Fin 4} (h : i ≠ j) : vertex i ≠ vertex j := by
  rw [← dist_pos, regular_dist h]
  positivity

/-- Attainment by an explicit quartet in Euclidean four-space. -/
theorem regular_attains :
    invertedCoefficient (vertex 0) (vertex 1) (vertex 2) (vertex 3) = coefficient 1 1 1 := by
  apply (at_points (vertex_ne (by decide)) (vertex_ne (by decide)) (vertex_ne (by decide))
    (vertex_ne (by decide)) (vertex_ne (by decide)) (vertex_ne (by decide))).2.mpr
  simp only [regular_dist (show (1 : Fin 4) ≠ 2 by decide), regular_dist (show (0 : Fin 4) ≠ 3 by decide),
    regular_dist (show (2 : Fin 4) ≠ 0 by decide), regular_dist (show (1 : Fin 4) ≠ 3 by decide),
    regular_dist (show (0 : Fin 4) ≠ 1 by decide), regular_dist (show (2 : Fin 4) ≠ 3 by decide),
    and_self]

end FourPoints

