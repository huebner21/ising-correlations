import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Sharp maximum of the four-dimensional simplex coefficient

The starting point is the two-dimensional simplex formula in Section 6 of the paper.
The proof uses the classical weighted arithmetic–harmonic mean inequality.
A sum of squares gives strictness in a single cyclic orbit. Integrability and
invariance of Lebesgue area are proved here for the actual open simplex.
-/

open MeasureTheory Set Filter
noncomputable section
namespace FourShape

/-- The gap in weighted Cauchy–Schwarz, in three coordinates. -/
theorem gap_identity {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (a b c : ℝ) :
    (a*x + b*y + c*z) * (a/x + b/y + c/z) - (a+b+c)^2 =
      a*b*(x-y)^2/(x*y) + b*c*(y-z)^2/(y*z) + c*a*(z-x)^2/(z*x) := by
  field_simp
  ring

/-- Strict weighted HM–AM with unnormalised positive weights. -/
theorem harmonic_strict {x y z a b c : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hne : ¬ (x = y ∧ y = z)) :
    (a/x + b/y + c/z)⁻¹ < (a*x + b*y + c*z)/(a+b+c)^2 := by
  rw [← one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul,
    ← sub_pos, gap_identity hx hy hz]
  apply add_pos_of_pos_of_nonneg _ (by positivity)
  by_cases h : x = y
  · have h' : y ≠ z := fun e => hne ⟨h, e⟩
    exact add_pos_of_nonneg_of_pos (by positivity)
      (div_pos (mul_pos (mul_pos hb hc) (sq_pos_of_ne_zero (sub_ne_zero.mpr h'))) (mul_pos hy hz))
  · exact add_pos_of_pos_of_nonneg
      (div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr h))) (mul_pos hx hy))
      (by positivity)

/-- The open barycentric simplex, parametrised by the first two coordinates. -/
def third (p : ℝ × ℝ) : ℝ := 1 - p.2 - p.1

def simplex : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ 0 < p.2 ∧ 0 < third p}

def rotate (p : ℝ × ℝ) : ℝ × ℝ := (p.2, third p)

@[simp] theorem third_rotate (p : ℝ × ℝ) : third (rotate p) = p.1 := by
  simp only [rotate, third]
  ring

theorem simplex_open : IsOpen simplex := by
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd).inter
      (isOpen_lt continuous_const ((continuous_const.sub continuous_snd).sub continuous_fst)))

theorem simplex_pos : 0 < volume simplex :=
  simplex_open.measure_pos volume ⟨(1/3,1/3), by norm_num [simplex, third]⟩

theorem rotate_preimage : rotate ⁻¹' simplex = simplex := by
  ext p
  change (0 < p.2 ∧ 0 < third p ∧ 0 < third (rotate p)) ↔
    (0 < p.1 ∧ 0 < p.2 ∧ 0 < third p)
  rw [third_rotate]
  tauto

/-- A swap and a reflection of each vertical fibre preserve area. -/
theorem rotate_preserving :
    MeasurePreserving rotate (volume.restrict simplex) (volume.restrict simplex) := by
  have ref : MeasurePreserving (fun p : ℝ × ℝ => (p.1, 1-p.1-p.2)) volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product
      (μc := (volume : Measure ℝ)) (μd := (volume : Measure ℝ))
      (g := fun u v : ℝ => 1-u-v)
      ((measurable_const.sub measurable_fst).sub measurable_snd)
      (Eventually.of_forall fun u => Measure.map_sub_left_eq_self (volume : Measure ℝ) (1-u))
  have rot : MeasurePreserving rotate volume volume := ref.comp Measure.measurePreserving_swap
  simpa only [rotate_preimage] using rot.restrict_preimage simplex_open.measurableSet

/-- Reciprocal quadratic form in the simplex formula, with Y = (x,y,z). -/
def kernel (x y z : ℝ) (p : ℝ × ℝ) : ℝ :=
  (p.2 * third p / x + third p * p.1 / y + p.1 * p.2 / z)⁻¹

def coefficient (x y z : ℝ) : ℝ :=
  (∫ p in simplex, kernel x y z p) / (3 * (x+y+z))

theorem kernel_measurable (x y z : ℝ) : Measurable (kernel x y z) := by
  unfold kernel third
  fun_prop

theorem kernel_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    {p : ℝ × ℝ} (hp : p ∈ simplex) : 0 < kernel x y z p := by
  obtain ⟨hu,hv,hw⟩ := hp
  unfold kernel
  positivity


private def corner (p : ℝ × ℝ) : ℝ := (Real.sqrt p.1)⁻¹ * (Real.sqrt p.2)⁻¹

private theorem corner_integrable : IntegrableOn corner simplex := by
  have sq : IntegrableOn (fun x : ℝ => (Real.sqrt x)⁻¹) (Ioo 0 1) := by
    have r : IntegrableOn (fun x : ℝ => x ^ (-(1/2 : ℝ))) (Ioo 0 1) :=
      (intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by norm_num)
    refine r.congr_fun ?_ measurableSet_Ioo
    intro x h
    exact (Real.rpow_neg h.1.le _).trans (congrArg Inv.inv (Real.sqrt_eq_rpow x).symm)
  have both : IntegrableOn corner ((Ioo 0 1) ×ˢ (Ioo 0 1)) := by
    unfold IntegrableOn
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact Integrable.mul_prod sq sq
  refine both.mono_set ?_
  rintro p ⟨hu,hv,hw⟩
  unfold third at hw
  exact ⟨⟨hu, by linarith⟩, ⟨hv, by linarith⟩⟩

private theorem corner_bound {u v w : ℝ} (hu : 0 < u) (hv : 0 < v) (hw : 0 < w) :
    w / (v*w + w*u + u*v) ≤ (Real.sqrt u)⁻¹ * (Real.sqrt v)⁻¹ := by
  rw [← mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have h : Real.sqrt u * Real.sqrt v ≤ u+v := by
    nlinarith [sq_nonneg (Real.sqrt u - Real.sqrt v), Real.sq_sqrt hu.le, Real.sq_sqrt hv.le]
  nlinarith [mul_le_mul_of_nonneg_left h hw.le, mul_pos hu hv]

theorem rotated_integrable {f : ℝ × ℝ → ℝ} (h : IntegrableOn f simplex) :
    IntegrableOn (fun p => f (rotate p)) simplex :=
  (rotate_preserving.integrable_comp h.aestronglyMeasurable).mpr h

/-- Each corner singularity is dominated by a product of integrable
one-dimensional inverse square roots. -/
theorem center_integrable : IntegrableOn (kernel 1 1 1) simplex := by
  have h₀ := corner_integrable
  have h₁ := rotated_integrable h₀
  have h₂ := rotated_integrable h₁
  refine ((Integrable.add h₀ h₁).add h₂).mono'
    (kernel_measurable 1 1 1).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem simplex_open.measurableSet] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (kernel_pos zero_lt_one zero_lt_one zero_lt_one hp)]
  obtain ⟨hu, hv, hw⟩ := hp
  let d := p.2 * third p + third p * p.1 + p.1 * p.2
  have h₁' := corner_bound hv hw hu
  have h₂' := corner_bound hw hu hv
  rw [show third p*p.1 + p.1*p.2 + p.2*third p = d by unfold d; ring] at h₁'
  rw [show p.1*p.2 + p.2*third p + third p*p.1 = d by unfold d; ring] at h₂'
  have e : kernel 1 1 1 p = third p / d + p.1 / d + p.2 / d := by
    rw [← add_div, ← add_div, show third p+p.1+p.2 = 1 by unfold third; ring]
    simp [kernel, d]
  rw [e]
  simp only [Pi.add_apply, corner, show (rotate (rotate p)).2 = p.1 from third_rotate p]
  exact add_le_add (add_le_add (corner_bound hu hv hw) h₁') h₂'


/-- Only three rotations, with the same positive Y values throughout. -/
theorem orbit_strict {x y z a b c : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hne : ¬ (x = y ∧ y = z)) :
    (a/x + b/y + c/z)⁻¹ + (b/x + c/y + a/z)⁻¹ + (c/x + a/y + b/z)⁻¹ <
    (x+y+z) * (a+b+c)⁻¹ := by
  apply lt_of_lt_of_eq (add_lt_add
    (add_lt_add (harmonic_strict hx hy hz ha hb hc hne) (harmonic_strict hx hy hz hb hc ha hne))
    (harmonic_strict hx hy hz hc ha hb hne))
  rw [show b+c+a = a+b+c by ring, show c+a+b = a+b+c by ring]
  have hs : 0 < a+b+c := by positivity
  field_simp
  ring

theorem kernel_orbit_strict {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hne : ¬ (x = y ∧ y = z)) {p : ℝ × ℝ} (hp : p ∈ simplex) :
    kernel x y z p + kernel x y z (rotate p) + kernel x y z (rotate (rotate p)) <
    (x+y+z) * kernel 1 1 1 p := by
  obtain ⟨hu,hv,hw⟩ := hp
  simp only [kernel, third_rotate, div_one, show (rotate (rotate p)).2 = p.1 from third_rotate p]
  exact orbit_strict hx hy hz (mul_pos hv hw) (mul_pos hw hu) (mul_pos hu hv) hne

theorem kernel_diagonal (x : ℝ) (p : ℝ × ℝ) :
    kernel x x x p = x * kernel 1 1 1 p := by
  simp only [kernel, div_one, ← add_div]
  rw [div_eq_mul_inv, mul_inv, inv_inv]
  ring

theorem kernel_integrable {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    IntegrableOn (kernel x y z) simplex := by
  by_cases h : x = y ∧ y = z
  · obtain ⟨rfl,rfl⟩ := h
    simp_rw [show kernel x x x = fun p => x * kernel 1 1 1 p from funext (kernel_diagonal x)]
    exact Integrable.const_mul center_integrable x
  refine (Integrable.const_mul center_integrable (x+y+z)).mono'
    (kernel_measurable x y z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem simplex_open.measurableSet] with p hp
  rw [Real.norm_eq_abs, abs_of_pos (kernel_pos hx hy hz hp)]
  have step {q : ℝ × ℝ} (hq : q ∈ simplex) : rotate q ∈ simplex := by
    change q ∈ rotate ⁻¹' simplex
    rwa [rotate_preimage]
  exact le_trans (le_trans (le_add_of_nonneg_right (kernel_pos hx hy hz (step hp)).le)
    (le_add_of_nonneg_right (kernel_pos hx hy hz (step (step hp))).le))
      (kernel_orbit_strict hx hy hz h hp).le

theorem integral_rotate {f : ℝ × ℝ → ℝ} (h : IntegrableOn f simplex) :
    (∫ p in simplex, f (rotate p)) = ∫ p in simplex, f p := by
  have hm : AEStronglyMeasurable f ((volume.restrict simplex).map rotate) := by
    rw [rotate_preserving.map_eq]
    exact h.aestronglyMeasurable
  rw [← integral_map rotate_preserving.measurable.aemeasurable hm, rotate_preserving.map_eq]


theorem integral_pos_on_simplex {f : ℝ × ℝ → ℝ} (h : IntegrableOn f simplex)
    (hp : ∀ p ∈ simplex, 0 < f p) : 0 < ∫ p in simplex, f p := by
  have hn : 0 ≤ᵐ[volume.restrict simplex] f := by
    filter_upwards [ae_restrict_mem simplex_open.measurableSet] with p h₁ using (hp p h₁).le
  apply (integral_pos_iff_support_of_nonneg_ae hn h).mpr
  have sub : simplex ⊆ Function.support f := fun p h₁ => (hp p h₁).ne'
  apply lt_of_lt_of_le _ (measure_mono sub)
  rw [Measure.restrict_apply_self]
  exact simplex_pos

theorem coefficient_pos {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    0 < coefficient x y z :=
  div_pos (integral_pos_on_simplex (kernel_integrable hx hy hz)
    (fun _ hp => kernel_pos hx hy hz hp)) (by positivity)

theorem coefficient_diagonal {x : ℝ} (hx : 0 < x) :
    coefficient x x x = coefficient 1 1 1 := by
  unfold coefficient
  simp_rw [kernel_diagonal x]
  rw [integral_const_mul]
  field_simp

/-- Only ratios of the Y parameters affect the coefficient. -/
theorem coefficient_scale {x y z t : ℝ} (ht : 0 < t) (hx : 0 < x) (hy : 0 < y)
    (hz : 0 < z) : coefficient (t*x) (t*y) (t*z) = coefficient x y z := by
  have hk (p : ℝ × ℝ) : kernel (t*x) (t*y) (t*z) p = t * kernel x y z p := by
    unfold kernel
    rw [show p.2 * third p / (t*x) + third p * p.1 / (t*y) + p.1 * p.2 / (t*z) =
      (p.2 * third p / x + third p * p.1 / y + p.1 * p.2 / z)/t by field_simp]
    rw [div_eq_mul_inv, mul_inv, inv_inv, mul_comm]
  unfold coefficient
  simp_rw [hk]
  rw [integral_const_mul, ← mul_add, ← mul_add]
  field_simp

/-- Strictness survives integration because the pointwise gap is positive
on the entire open simplex of positive area. -/
theorem coefficient_strict {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hne : ¬ (x = y ∧ y = z)) : coefficient x y z < coefficient 1 1 1 := by
  have h₀ := kernel_integrable hx hy hz
  have h₁ := rotated_integrable h₀
  have h₂ := rotated_integrable h₁
  have ha := Integrable.const_mul center_integrable (x+y+z)
  have hb := Integrable.add h₀ h₁
  have hc := hb.add h₂
  have pos := integral_pos_on_simplex (ha.sub hc)
    (fun _ hp => sub_pos.mpr (kernel_orbit_strict hx hy hz hne hp))
  rw [integral_sub' ha hc, integral_const_mul, integral_add' hb h₂, integral_add' h₀ h₁,
    integral_rotate h₁, integral_rotate h₀] at pos
  unfold coefficient
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  linarith only [pos]

/-- Sharp maximum and complete equality case, for all positive parameters. -/
theorem tetrahedral_maximum {x y z : ℝ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) :
    coefficient x y z ≤ coefficient 1 1 1 ∧
    (coefficient x y z = coefficient 1 1 1 ↔ x = y ∧ y = z) := by
  by_cases h : x = y ∧ y = z
  · have eq : coefficient x y z = coefficient 1 1 1 := by
      rw [← h.2, ← h.1]
      exact coefficient_diagonal hx
    exact ⟨eq.le, iff_of_true eq h⟩
  · have lt := coefficient_strict hx hy hz h
    exact ⟨lt.le, iff_of_false lt.ne h⟩

/-- With a common positive length scale t and the three opposite distance
products a, b, c, the inverted side lengths are a/t, b/t, c/t. -/
theorem opposite_products {a b c t : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (ht : 0 < t) :
    let q := coefficient ((a/t)^2)⁻¹ ((b/t)^2)⁻¹ ((c/t)^2)⁻¹
    q ≤ coefficient 1 1 1 ∧ (q = coefficient 1 1 1 ↔ a = b ∧ b = c) := by
  dsimp only
  have h := tetrahedral_maximum (inv_pos.mpr (pow_pos (div_pos ha ht) 2))
    (inv_pos.mpr (pow_pos (div_pos hb ht) 2)) (inv_pos.mpr (pow_pos (div_pos hc ht) 2))
  rw [inv_inj, inv_inj, sq_eq_sq₀ (div_pos ha ht).le (div_pos hb ht).le,
    sq_eq_sq₀ (div_pos hb ht).le (div_pos hc ht).le, div_left_inj' ht.ne', div_left_inj' ht.ne'] at h
  exact h

end FourShape
