import Mathlib.Tactic.LinearCombination
import FourValue
import FourIntegrated
import FourMass

open MeasureTheory FourShape FourValue
noncomputable section
namespace FourError

theorem stability {x y z l h : ℝ} (hl : 0 < l) (h₁ : l ≤ x) (h₂ : l ≤ y)
    (h₃ : l ≤ z) (k₁ : x ≤ h) (k₂ : y ≤ h) (k₃ : z ≤ h) :
    FourIntegrated.spread x y z / (18*(x+y+z)*h) ≤ coefficient 1 1 1 - coefficient x y z ∧
    coefficient 1 1 1 - coefficient x y z ≤ FourIntegrated.spread x y z / (18*(x+y+z)*l) :=
  FourIntegrated.stability FourMass.mass hl h₁ h₂ h₃ k₁ k₂ k₃

def partialValue (N : ℕ) := (2/9 : ℝ) *
    ∫ s in (0:ℝ)..1, -Real.log s * ∑ k ∈ Finset.range N, (s*(1-s))^k

theorem error (N : ℕ) : coefficient 1 1 1 - partialValue N ∈
    Set.Icc (0:ℝ) ((8/27)*(1/4:ℝ)^N) := by
  let f (s : ℝ) := -Real.log s * ∑ k ∈ Finset.range N, (s*(1-s))^k
  have hf : IntervalIntegrable f volume 0 1 := by
    refine intervalIntegral.intervalIntegrable_log'.neg.mul_continuousOn ?_
    fun_prop
  let g (s : ℝ) := logTerm s - f s
  have hg : IntervalIntegrable g volume 0 1 := logTerm_integrable.sub hf
  let c := (4/3 : ℝ)*(1/4:ℝ)^N
  have eq : coefficient 1 1 1 - partialValue N = 2/9 * ∫ s in (0:ℝ)..1, g s := by
    unfold g
    rw [intervalIntegral.integral_sub logTerm_integrable hf, mul_sub, value]
    rfl
  have hpt (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) :
      0 ≤ g s ∧ g s ≤ c * (-Real.log s) := by
    have hn := neg_nonneg.mpr (Real.log_nonpos hs.1 hs.2)
    let q := s*(1-s)
    have hq : 0 ≤ q := mul_nonneg hs.1 (sub_nonneg.mpr hs.2)
    have hq' : q ≤ 1/4 := by unfold q; nlinarith [sq_nonneg (2*s-1)]
    have den : 3/4 ≤ poly s := by unfold poly; nlinarith [sq_nonneg (2*s-1)]
    have hsum : (∑ k ∈ Finset.range N, q^k) * poly s = 1 - q^N := by
      rw [show poly s = 1-q by unfold poly q; ring, geom_sum_mul_neg]
    have h : g s = q^N / poly s * (-Real.log s) := by
      change -Real.log s / poly s - -Real.log s * (∑ k ∈ Finset.range N, q^k) = _
      have hpos := poly_pos s
      field_simp
      linear_combination Real.log s * hsum
    rw [h]
    have hpos := poly_pos s
    refine ⟨by positivity, mul_le_mul_of_nonneg_right ?_ hn⟩
    rw [div_le_iff₀ hpos]
    calc
      _ ≤ (1/4:ℝ)^N := pow_le_pow_left₀ hq hq' N
      _ = c * (3/4) := by unfold c; ring
      _ ≤ c * poly s := mul_le_mul_of_nonneg_left den (by unfold c; positivity)
  have pos : 0 ≤ ∫ s in (0:ℝ)..1, g s :=
    intervalIntegral.integral_nonneg zero_le_one fun s hs => (hpt s hs).1
  have ub := intervalIntegral.integral_mono_on zero_le_one hg
    (intervalIntegral.intervalIntegrable_log'.neg.const_mul c) (fun s hs => (hpt s hs).2)
  simp only [Pi.neg_apply] at ub
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg,
    integral_log_from_zero, Real.log_one] at ub
  rw [eq]
  constructor
  · positivity
  · unfold c at ub; linarith only [ub]
end FourError
