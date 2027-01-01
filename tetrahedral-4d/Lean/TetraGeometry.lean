import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Geometry of the opposite products after putting one point at the origin.
The statements hold in every real inner product space, including Euclidean
three-space. All distances are taken between finite points. -/
namespace TetraGeometry

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def invert (x : V) : V := (‖x‖ ^ 2)⁻¹ • x

/-- The unit inversion identity, in product form. Compare also Mathlib's
EuclideanGeometry.dist_inversion_inversion for arbitrary center and radius. -/
theorem inversion {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) :
    dist (invert x) (invert y) * (‖x‖ * ‖y‖) = dist x y := by
  have px := norm_pos_iff.mpr hx
  have py := norm_pos_iff.mpr hy
  rw [dist_eq_norm, dist_eq_norm]
  have h : (‖invert x - invert y‖ * (‖x‖ * ‖y‖)) ^ 2 = ‖x - y‖ ^ 2 := by
    rw [mul_pow, norm_sub_sq_real, norm_sub_sq_real]
    unfold invert
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (pow_pos px 2)), abs_of_pos (inv_pos.mpr (pow_pos py 2)),
      real_inner_smul_left, real_inner_smul_right]
    field_simp
    ring
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with he | he
  · exact he
  · have hs := mul_nonneg (norm_nonneg (invert x - invert y))
      (mul_nonneg (norm_nonneg x) (norm_nonneg y))
    linarith only [he, hs, norm_nonneg (x-y)]

/-- The three opposite products have a common positive scale. -/
theorem products {x y z : V} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ t : ℝ, 0 < t ∧
      dist x y * ‖z‖ = t * dist (invert x) (invert y) ∧
      dist y z * ‖x‖ = t * dist (invert y) (invert z) ∧
      dist z x * ‖y‖ = t * dist (invert z) (invert x) := by
  refine ⟨‖x‖ * ‖y‖ * ‖z‖, mul_pos
    (mul_pos (norm_pos_iff.mpr hx) (norm_pos_iff.mpr hy)) (norm_pos_iff.mpr hz), ?_, ?_, ?_⟩
  · rw [← inversion hx hy]
    ring
  · rw [← inversion hy hz]
    ring
  · rw [← inversion hz hx]
    ring

theorem equal_products_iff {x y z : V} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (dist x y * ‖z‖ = dist y z * ‖x‖ ∧ dist y z * ‖x‖ = dist z x * ‖y‖) ↔
    (dist (invert x) (invert y) = dist (invert y) (invert z) ∧
     dist (invert y) (invert z) = dist (invert z) (invert x)) := by
  obtain ⟨t, ht, h₁, h₂, h₃⟩ := products hx hy hz
  rw [h₁, h₂, h₃, mul_right_inj' ht.ne', mul_right_inj' ht.ne']
/-- For points 0, x, y, z, one of the opposite two-point products. -/
noncomputable def pairProduct (p : ℝ) (x y z : V) : ℝ :=
  (dist x y) ^ (-p) * ‖z‖ ^ (-p)

omit [InnerProductSpace ℝ V] in
theorem product_length {p : ℝ} (hp : 0 < p) (x y z : V) :
    (pairProduct p x y z) ^ ((-1 : ℝ) / p) = dist x y * ‖z‖ := by
  unfold pairProduct
  rw [← Real.mul_rpow dist_nonneg (norm_nonneg _),
    ← Real.rpow_mul (mul_nonneg dist_nonneg (norm_nonneg _))]
  have h : -p * (-1 / p) = 1 := by field_simp
  rw [h, Real.rpow_one]

/-- Metric triangle inequality after inversion, allowing collinearity. -/
theorem triangle {x y z : V} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    dist x y * ‖z‖ ≤ dist y z * ‖x‖ + dist z x * ‖y‖ := by
  obtain ⟨t, ht, h₁, h₂, h₃⟩ := products hx hy hz
  rw [h₁, h₂, h₃, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ ht.le
  rw [dist_comm (invert x) (invert y)]
  exact dist_triangle _ _ _

omit [InnerProductSpace ℝ V] in
theorem pair_pos {p : ℝ} {x y z : V} (h : x ≠ y) (hz : z ≠ 0) :
    0 < pairProduct p x y z :=
  mul_pos (Real.rpow_pos_of_pos (dist_pos.mpr h) _)
    (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz) _)

/-- The conclusion unfolds to the Feasible predicate of the shape theorem. -/
theorem feasible {p : ℝ} (hp : 0 < p) {x y z : V}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    let a := pairProduct p x y z
    let b := pairProduct p y z x
    let c := pairProduct p z x y
    let L := fun t : ℝ => t ^ ((-1 : ℝ) / p)
    0 < a ∧ 0 < b ∧ 0 < c ∧
    L a ≤ L b + L c ∧ L b ≤ L a + L c ∧ L c ≤ L a + L b := by
  dsimp only
  simp only [product_length hp]
  exact ⟨pair_pos hxy hz, pair_pos hyz hx, pair_pos hzx hy, triangle hx hy hz,
    (triangle hy hz hx).trans_eq (add_comm _ _), triangle hz hx hy⟩

theorem equal_pairs_iff {p : ℝ} (hp : 0 < p) {x y z : V}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    (pairProduct p x y z = pairProduct p y z x ∧
     pairProduct p y z x = pairProduct p z x y) ↔
    (dist (invert x) (invert y) = dist (invert y) (invert z) ∧
     dist (invert y) (invert z) = dist (invert z) (invert x)) := by
  rw [← equal_products_iff hx hy hz]
  constructor
  · intro h
    rw [← product_length hp x y z, ← product_length hp y z x, ← product_length hp z x y,
      h.1, h.2]
    exact ⟨rfl,rfl⟩
  · intro h
    simp only [pairProduct, ← Real.mul_rpow dist_nonneg (norm_nonneg _), h.1, h.2]
    simp

end TetraGeometry
