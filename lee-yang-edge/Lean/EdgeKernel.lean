import EdgeWindow
import Mathlib.MeasureTheory.Integral.Bochner.Set
open Real Set MeasureTheory
noncomputable section
namespace EdgeKernel

/-- Bernoulli bound relative to the endpoint of the support. -/
lemma deficit {x R : ℝ} (n : ℕ) (hx : 0 ≤ x) (h : x ≤ R) (hu : R ≤ 1) :
    x^n * (1+n*(R-x)) ≤ R^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, mul_assoc]
    have hn : 0 ≤ (n:ℝ) := by positivity
    have e : x * (1+((n:ℝ)+1)*(R-x)) ≤ (1+n*(R-x))*R := by
      nlinarith [mul_nonneg hn (sq_nonneg (R-x)),
        mul_nonneg (sub_nonneg.mpr (h.trans hu)) (sub_nonneg.mpr h)]
    calc
      _ ≤ x^n * ((1+n*(R-x))*R) :=
        mul_le_mul_of_nonneg_left e (pow_nonneg hx _)
      _ = x^n * (1+n*(R-x)) * R := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (hx.trans h)

/-- The upper kernel estimate holds with constant one. -/
theorem upper {x Q : ℝ} (n : ℕ) (hQ : 0 ≤ Q) (hx : 0 ≤ x) (h : x ≤ exp (-Q)) :
    x^n ≤ exp (-Q)^n * (1+n*Q) / (1+n*(1-x)) := by
  have hr := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hQ)
  have he : 1 - exp (-Q) ≤ Q := by linarith [Real.add_one_le_exp (-Q)]
  have hn : 0 ≤ (n:ℝ) := by positivity
  have hp := sub_nonneg.mpr (h.trans hr)
  apply (le_div_iff₀ (by positivity)).mpr
  have e := mul_le_mul (pow_le_pow_left₀ hx h n) (mul_le_mul_of_nonneg_left he hn)
    (mul_nonneg hn (sub_nonneg.mpr hr)) (by positivity)
  linarith [deficit n hx h hr]

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

lemma moment_integrable (n : ℕ) (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    Integrable (fun x : ℝ => x^n) μ := by
  apply (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hx.1 _)]
  exact pow_le_one₀ hx.1 hx.2

theorem upper_integral {Q : ℝ} (n : ℕ) (hQ : 0 ≤ Q)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) (exp (-Q))) :
    (∫ x, x^n ∂μ) ≤ exp (-Q)^n * (1+n*Q) * (∫ x, 1 / (1+n*(1-x)) ∂μ) := by
  have h1 : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 :=
    hs.mono fun _ hx => ⟨hx.1, hx.2.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hQ))⟩
  have hi : Integrable (fun x : ℝ => 1 / (1+n*(1-x))) μ := by
    apply (integrable_const (1:ℝ)).mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards [h1] with x hx
    have := sub_nonneg.mpr hx.2
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
    exact le_add_of_nonneg_right (by positivity)
  rw [← integral_const_mul]
  apply integral_mono_ae (moment_integrable n h1) (hi.const_mul _)
  filter_upwards [hs] with x hx
  simpa only [← mul_div_assoc, mul_one] using upper n hQ hx.1 hx.2

/-- The two inputs are the real-field comparison and the central-binomial normalization. -/
theorem upper_normalized {Q M c C : ℝ} (n : ℕ) (hQ : 0 ≤ Q)
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) (exp (-Q))) (hc : 0 < c) (hM : 0 ≤ M)
    (hfield : (∫ x, 1 / (1+n*(1-x)) ∂μ) ≤ M / √(n:ℝ))
    (hnorm : 1 / √(n:ℝ) ≤ C*c) :
    (∫ x, x^n ∂μ) / c ≤ C * (1+n*Q) * M * exp (-((n:ℝ)*Q)) := by
  rw [div_le_iff₀ hc, ← mul_neg, Real.exp_nat_mul]
  refine (upper_integral n hQ hs).trans ?_
  have hi := hfield.trans (show M / √(n:ℝ) ≤ M * (C*c) by
    simpa only [← mul_div_assoc, mul_one] using mul_le_mul_of_nonneg_left hnorm hM)
  exact (mul_le_mul_of_nonneg_left hi (show 0 ≤ exp (-Q)^n * (1+n*Q) by positivity)).trans_eq
    (by ring)
/-- The square of the cosine is 1-Lipschitz in the squared angle. -/
lemma cos_diff {a θ : ℝ} (ht : 0 ≤ θ) (ha : θ ≤ a) :
    cos θ ^ 2 - cos a ^ 2 ≤ a^2 - θ^2 := by
  have t := Real.sin_sq_le_sq (x:=a+θ)
  have s := Real.sin_sq_le_sq (x:=a-θ)
  have e : cos θ ^ 2 - cos a ^ 2 = sin (a+θ) * sin (a-θ) := by
    rw [Real.sin_add, Real.sin_sub]
    linear_combination cos θ ^ 2 * (Real.sin_sq_add_cos_sq a).symm +
      cos a ^ 2 * (Real.sin_sq_add_cos_sq θ)
  have b : |sin (a+θ)| ≤ a+θ := by nlinarith [sq_abs (sin (a+θ))]
  have c : |sin (a-θ)| ≤ a-θ := by nlinarith [sq_abs (sin (a-θ))]
  rw [e]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_mul b c (abs_nonneg _) (by linarith)).trans_eq (by ring)

/-- Lower moment kernel on the interval used for counting zeros. -/
theorem lower {x a θ : ℝ} {n : ℕ} (ht : 0 ≤ θ) (ha : θ ≤ a) (hu : a^2 ≤ 1/2)
    (hd : (n:ℝ)*(a^2-θ^2) = 2) (hx : cos a ^ 2 ≤ x) :
    exp (-4) * (cos θ ^ 2)^n ≤ x^n := by
  have xh : 1/2 ≤ x := by
    rw [Real.cos_sq'] at hx
    linarith [Real.sin_sq_le_sq (x:=a)]
  have he : cos θ ^ 2 ≤ x * exp (2*(a^2-θ^2)) := by
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*(a^2-θ^2)))
      (show 0 ≤ x by linarith)
    nlinarith [cos_diff ht ha, mul_nonneg (sub_nonneg.mpr xh)
      (show 0 ≤ a^2-θ^2 by nlinarith)]
  have h := pow_le_pow_left₀ (sq_nonneg _) he n
  rw [mul_pow, ← Real.exp_nat_mul, show (n:ℝ)*(2*(a^2-θ^2)) = 4 by linarith] at h
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_comm]
  exact h

theorem lower_integral {a θ : ℝ} {n : ℕ} (ht : 0 ≤ θ) (ha : θ ≤ a) (hu : a^2 ≤ 1/2)
    (hd : (n:ℝ)*(a^2-θ^2) = 2) (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1) :
    μ.real (Icc (cos a ^ 2) 1) * (exp (-4) * (cos θ ^ 2)^n) ≤ ∫ x, x^n ∂μ := by
  let c := exp (-4) * (cos θ ^ 2)^n
  have h := integral_indicator_const (μ:=μ) c (s:=Icc (cos a ^ 2) 1) measurableSet_Icc
  rw [smul_eq_mul] at h
  rw [← h]
  apply integral_mono_ae ((integrable_const c).indicator measurableSet_Icc) (moment_integrable n hs)
  filter_upwards [hs] with x hx
  by_cases h : x ∈ Icc (cos a ^ 2) 1
  · rw [indicator_of_mem h]
    exact lower ht ha hu hd h.1
  · rw [indicator_of_notMem h]
    exact pow_nonneg hx.1 n

/-- The squared-angle lower bound by integrating the tangent inequality. -/
lemma angle_lower {θ : ℝ} (ht : 0 ≤ θ) (hu : θ ≤ 1/2) :
    θ^2 ≤ -log (cos θ ^ 2) := by
  let f := fun x : ℝ => -2*log (cos x) - x^2
  have hp : ∀ x ∈ Icc (0:ℝ) (1/2), x < π/2 := by
    intro x hx
    linarith [Real.two_le_pi, hx.2]
  have hd : ∀ x ∈ Icc (0:ℝ) (1/2), HasDerivAt f (2*(tan x - x)) x := by
    intro x hx
    have hc := Real.cos_pos_of_mem_Ioo
      (show x ∈ Ioo (-(π/2)) (π/2) from ⟨by linarith [hx.1, Real.pi_pos], hp x hx⟩)
    have h := (((Real.hasDerivAt_cos x).log hc.ne').const_mul (-2)).sub
      ((hasDerivAt_id' x).pow 2)
    convert h using 1
    rw [Real.tan_eq_sin_div_cos]
    norm_num
    ring
  have hm : MonotoneOn f (Icc (0:ℝ) (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    have hi := interior_subset hx
    rw [(hd x hi).deriv]
    exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.le_tan hi.1 (hp x hi)))
  have h := hm (show (0:ℝ) ∈ Icc (0:ℝ) (1/2) by norm_num) ⟨ht,hu⟩ ht
  simp [f] at h
  rw [Real.log_pow]
  norm_num
  linarith

end EdgeKernel
