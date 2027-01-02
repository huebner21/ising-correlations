import EdgeMoment

open Real Set MeasureTheory
noncomputable section
namespace EdgeMoment

/-- Resolvent comparison at tanh h = √g. -/
theorem inverse_comparison {g x : ℝ} (hg : 0 < g) (hx : 0 ≤ x) (h : x ≤ 1-g) :
    1/(1-x) ≤ 2 * (1/(1-(1-g)*x)) := by
  have ha : 0 < 1-x := by linarith
  have hb : 0 < 1-(1-g)*x := by nlinarith
  rw [← mul_div_assoc, div_le_div_iff₀ ha hb]
  nlinarith

theorem susceptibility_integral {X : Type} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] [CompactSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {x : X → ℝ} (hc : Continuous x) {g : ℝ} (hg : 0 < g) (hx : ∀ u, x u ∈ Icc (0:ℝ) (1-g)) :
    (∫ u, 1/(1-x u) ∂μ) ≤ 2 * ∫ u, 1/(1-(1-g)*x u) ∂μ := by
  rw [← integral_const_mul]
  have h1 (u : X) : 0 < 1 - x u := by linarith [(hx u).2]
  have h2 (u : X) : 0 < 1-(1-g)*x u := by nlinarith [(hx u).1, h1 u]
  have c1 : Continuous (fun u => 1/(1-x u)) :=
    continuous_const.div (by fun_prop) fun u => (h1 u).ne'
  have c2 : Continuous (fun u => 1/(1-(1-g)*x u)) :=
    continuous_const.div (by fun_prop) fun u => (h2 u).ne'
  exact integral_mono (c1.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((c2.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul 2)
    fun u => inverse_comparison hg (hx u).1 (hx u).2

/-- With t=Kc−K, the mean-field susceptibility lower bound and weak field
upper bound imply a thermal upper estimate for the gap. -/
theorem gap_thermal {g t c M χ : ℝ} (hg : 0 < g) (ht : 0 < t)
    (hc : 0 < c) (hm : 0 < M) (hχ : c/t ≤ χ)
    (hfield : √g*χ/2 ≤ M * g^((1:ℝ)/10)) :
    g ≤ (2*M/c)^((5:ℝ)/2) * t^((5:ℝ)/2) := by
  have h : g^((2:ℝ)/5) ≤ (2*M/c)*t := by
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hg ((1:ℝ)/10))
    rw [← rpow_add hg, show (2:ℝ)/5+1/10 = 1/2 by norm_num, ← sqrt_eq_rpow]
    have hχ' := mul_le_mul_of_nonneg_left hχ (sqrt_nonneg g)
    rw [← mul_div_assoc, div_le_iff₀ ht] at hχ'
    field_simp
    linarith only [hχ', mul_le_mul_of_nonneg_right hfield ht.le]
  have h' := rpow_le_rpow (by positivity) h (show (0:ℝ) ≤ 5/2 by norm_num)
  rw [← rpow_mul hg.le, show (2:ℝ)/5*(5/2)=1 by norm_num, rpow_one,
    mul_rpow (by positivity) ht.le] at h'
  exact h'

/-- The factor 1/2 in dK/dv cancels the 2 in dQ/dθ. At angle θ,
sin θ = √g ≤ tan θ. The variable u bounds |dθ/dK| through this relation. -/
theorem angle_thermal {g t A C p u : ℝ} (hg : 0 < g) (ht : 0 < t)
    (ha : 0 < A) (hc : 0 ≤ C) (hp : 0 < p)
    (hgap : g ≤ A*t^((5:ℝ)/2)) (hder : p*√g*u ≤ C*g^((8:ℝ)/15)) :
    u ≤ C/p*g^((1:ℝ)/30) ∧ u ≤ C/p*A^((1:ℝ)/30)*t^((1:ℝ)/12) := by
  have hu : u ≤ C/p*g^((1:ℝ)/30) := by
    apply le_of_mul_le_mul_left _ (show 0 < p * √g by positivity)
    apply hder.trans
    have he : g^((8:ℝ)/15) = √g * g^((1:ℝ)/30) := by
      rw [sqrt_eq_rpow, ← rpow_add hg]
      norm_num
    rw [he]
    exact le_of_eq (by field_simp)
  have he := rpow_le_rpow hg.le hgap (show (0:ℝ) ≤ 1/30 by norm_num)
  rw [mul_rpow ha.le (by positivity), ← rpow_mul ht.le, show (5:ℝ)/2*(1/30)=1/12 by norm_num] at he
  exact ⟨hu, hu.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left he (by positivity))⟩

/-- Thermal order of the displacement. The coordinate t can instead
be the distance in p, with a corresponding change to the constant. -/
theorem shift_thermal {g t A C q s : ℝ} (hg : 0 < g) (ht : 0 < t)
    (ha : 0 < A) (hc : 0 ≤ C) (hgap : g ≤ A*t^((5:ℝ)/2))
    (hshift : q-s ≤ C*g^((8:ℝ)/15)) :
    q-s ≤ C*A^((8:ℝ)/15)*t^((4:ℝ)/3) := by
  have he := rpow_le_rpow hg.le hgap (show (0:ℝ) ≤ 8/15 by norm_num)
  rw [mul_rpow ha.le (by positivity), ← rpow_mul ht.le, show (5:ℝ)/2*(8/15)=4/3 by norm_num] at he
  rw [mul_assoc]
  exact hshift.trans (mul_le_mul_of_nonneg_left he hc)

/-- End-to-end conversion from susceptibility and field bounds to the
threshold displacement in bond probability, allowing a fixed compact
interval estimate t ≤ L (pc−q) for the change of temperature variable. -/
theorem threshold_displacement {g t c M χ C q s pc L : ℝ} (hg : 0 < g) (ht : 0 < t)
    (hc : 0 < c) (hm : 0 < M) (hχ : c/t ≤ χ)
    (hfield : √g*χ/2 ≤ M * g^((1:ℝ)/10)) (hC : 0 ≤ C)
    (hshift : q-s ≤ C*g^((8:ℝ)/15)) (hL : 0 < L)
    (hq : q < pc) (hchange : t ≤ L*(pc-q)) :
    q-s ≤ C * (2*M/c)^((4:ℝ)/3) * L^((4:ℝ)/3) * (pc-q)^((4:ℝ)/3) := by
  have ha := gap_thermal hg ht hc hm hχ hfield
  have h := shift_thermal hg ht (by positivity) hC ha hshift
  rw [← rpow_mul (by positivity : 0 ≤ 2*M/c), show (5:ℝ)/2*(8/15)=4/3 by norm_num] at h
  have hi := rpow_le_rpow ht.le hchange (show (0:ℝ) ≤ 4/3 by norm_num)
  rw [mul_rpow hL.le (sub_nonneg.mpr hq.le)] at hi
  rw [mul_assoc (C * _)]
  exact h.trans (mul_le_mul_of_nonneg_left hi (by positivity))

end EdgeMoment
