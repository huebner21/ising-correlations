import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter Topology

namespace FourLimit

theorem sum_error {ι : Type*} (s : Finset ι) (w charge : ι → ℝ)
    (g e : ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (h : ∀ i ∈ s, |charge i - g| ≤ e) :
    |(∑ i ∈ s, w i * charge i) - (∑ i ∈ s, w i) * g| ≤
      (∑ i ∈ s, w i) * e := by
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [← mul_sub, abs_mul, abs_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (h i hi) (hw i hi)

theorem scalar {n T B g : ℕ → ℝ} {b : ℝ} (hb : 0 < b)
    (hn : Tendsto (fun k => n k / T k) atTop (𝓝 (1/2 : ℝ)))
    (hB : Tendsto (fun k => B k / T k) atTop (𝓝 b))
    (hg : Tendsto (fun k => B k * g k) atTop (𝓝 (1/3 : ℝ))) :
    Tendsto (fun k => n k * g k) atTop (𝓝 (1/(6*b))) := by
  have hh := (hn.mul hg).div hB hb.ne'
  rw [show (1/2:ℝ)*(1/3)/b = 1/(6*b) by ring] at hh
  apply hh.congr'
  filter_upwards [hB.eventually (lt_mem_nhds hb)] with k hk
  change 0 < B k / T k at hk
  have h₁ : B k ≠ 0 := by intro h; simp [h] at hk
  have h₂ : T k ≠ 0 := by intro h; simp [h] at hk
  change n k / T k * (B k * g k) / (B k / T k) = _
  field_simp

/-- Here c is log(L) times the charge. The discarded part includes the
critical replacement and the tails. Its convergence is an input. -/
theorem marked {ι : Type*} (s : ℕ → Finset ι) (w c : ℕ → ι → ℝ)
    (a e tail total : ℕ → ℝ) {v m : ℝ}
    (hw : ∀ᶠ k in atTop, ∀ i ∈ s k, 0 ≤ w k i)
    (hc : ∀ᶠ k in atTop, ∀ i ∈ s k, |c k i - a k| ≤ e k)
    (hd : ∀ᶠ k in atTop, total k = (∑ i ∈ s k, w k i * c k i) + tail k)
    (hW : Tendsto (fun k => ∑ i ∈ s k, w k i) atTop (𝓝 m))
    (hA : Tendsto a atTop (𝓝 v))
    (he : Tendsto e atTop (𝓝 0)) (ht : Tendsto tail atTop (𝓝 0)) :
    Tendsto total atTop (𝓝 (m*v)) := by
  have H := hW.mul he
  rw [mul_zero] at H
  have h0 : Tendsto (fun k => |(∑ i ∈ s k, w k i * c k i) -
      (∑ i ∈ s k, w k i) * a k|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ H
    filter_upwards [hw, hc] with k h₁ h₂
    exact sum_error (s k) (w k) (c k) (a k) (e k) h₁ h₂
  have h := (((tendsto_zero_iff_abs_tendsto_zero _).mpr h0).add (hW.mul hA)).add ht
  rw [zero_add, add_zero] at h
  apply h.congr'
  filter_upwards [hd] with k hk
  simp [hk]

/-- Inputs are log(L) L^4 I_0, L^4 W_0 and the defining exact relation for Q. -/
theorem normalization {I W Q n : ℕ → ℝ} {A b P S J : ℝ}
    (ha : 0 < A) (hp : 0 < P) (hs : 0 < S) (hb : b = P^2 * A^2)
    (hi : Tendsto I atTop (𝓝 ((A^4 * J) * (1/(6*b)))))
    (hw : Tendsto W atTop (𝓝 (A^2 * S)))
    (hd : ∀ᶠ k in atTop, n k * (1-Q k) * W k = 2 * I k) :
    Tendsto (fun k => n k * (1-Q k)) atTop (𝓝 (J/(3*P^2*S))) := by
  have hn : 0 < A^2*S := by positivity
  have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul hi).div hw hn.ne'
  rw [show 2*((A^4*J)*(1/(6*b)))/(A^2*S) = J/(3*P^2*S) by
        rw [hb]; field_simp; ring] at h
  apply h.congr'
  filter_upwards [hd, hw.eventually (lt_mem_nhds hn)] with k hk hpos
  change 2 * I k / W k = _
  exact (div_eq_iff (ne_of_gt hpos)).mpr hk.symm
end FourLimit
