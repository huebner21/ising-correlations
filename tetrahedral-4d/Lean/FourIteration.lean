import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite comparison of the charges

The input inequalities come from the random-current estimates in the paper.
Only a fixed finite set of offsets is needed. Its constants may be replaced
by their maximum before passing to the limit.
-/

open Filter Topology

namespace FourIteration

/-- Iterate the upper comparison at offsets i, i+40, ..., i+40(n-1).
The deliberately coarse coefficient 1 + n*d suffices when d tends to zero. -/
theorem finite (w : ℕ → ℝ) (i n : ℕ) {g e d U : ℝ}
    (hge : 0 ≤ g + e) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (step : ∀ k < n, w (i + 40*k) ≤ g + d*w (i + 40*(k+1)) + e)
    (last : w (i + 40*n) ≤ U) :
    w i ≤ (1 + n*d) * (g + e) + d^n * U := by
  induction n generalizing i with
  | zero =>
    simp at last ⊢
    linarith
  | succ n ih =>
    have shift (k : ℕ) : i + 40 + 40*k = i + 40*(k+1) := by omega
    have start : w i ≤ g + d*w (i + 40) + e := by
      simpa using step 0 (Nat.zero_lt_succ n)
    have tail : w (i + 40) ≤ (1 + n*d) * (g + e) + d^n * U := by
      apply ih (i + 40)
      · intro k hk
        rw [shift, shift]
        exact step (k+1) (Nat.succ_lt_succ hk)
      · rw [shift]
        exact last
    have nonneg := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) n)
      hd) (sub_nonneg.mpr hd')) hge
    rw [Nat.cast_succ, pow_succ]
    linarith only [start, mul_le_mul_of_nonneg_left tail hd, nonneg]

variable {α : Type*} {l : Filter α} {g e d T : α → ℝ}

/-- The fixed depth condition suffices for the power saving in the paper.
The exponent a can be arbitrarily small. -/
theorem power_tail (C : ℝ) (n : ℕ) {a b : ℝ} (hb : 0 < b) (hn : 1 < a*n)
    (hT : Tendsto T l atTop) (hg : Tendsto (fun t => T t * g t) l (𝓝 b)) :
    Tendsto (fun t => (C * T t ^ (-a))^n / g t) l (𝓝 0) := by
  have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hn)).comp hT
  have h := (ht.const_mul (C^n)).div hg hb.ne'
  rw [mul_zero, zero_div] at h
  apply h.congr'
  filter_upwards [hT.eventually (eventually_gt_atTop 0),
    hg.eventually_const_lt hb] with t ht hu
  have hgt : g t ≠ 0 := by intro hz; simp [hz] at hu
  change C^n * T t ^ (-(a * n - 1)) / (T t * g t) = _
  rw [show -(a * n - 1) = -a * n + 1 by ring, Real.rpow_add ht,
    Real.rpow_mul_natCast ht.le, Real.rpow_one, mul_pow]
  field_simp

/-- Squeeze a window from below by g-e and above by the finite iteration. -/
theorem window (w : α → ℕ → ℝ) (i n : ℕ) {U : ℝ}
    (hd : Tendsto d l (𝓝 0)) (he : Tendsto (fun t => e t / g t) l (𝓝 0))
    (htail : Tendsto (fun t => d t ^ n / g t) l (𝓝 0))
    (hpos : ∀ᶠ t in l, 0 < g t ∧ 0 ≤ e t ∧ 0 ≤ d t)
    (hlo : ∀ᶠ t in l, g t - e t ≤ w t i)
    (hstep : ∀ᶠ t in l, ∀ k < n,
      w t (i + 40*k) ≤ g t + d t * w t (i + 40*(k+1)) + e t)
    (hlast : ∀ᶠ t in l, w t (i + 40*n) ≤ U) :
    Tendsto (fun t => w t i / g t) l (𝓝 1) := by
  have one := tendsto_const_nhds (f := l) (x := (1 : ℝ))
  have lower := one.sub he
  have upper := ((one.add (hd.const_mul (n : ℝ))).mul (one.add he)).add
    (htail.mul_const U)
  simp only [sub_zero, mul_zero, add_zero, one_mul, zero_mul] at lower upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper ?_ ?_
  · filter_upwards [hpos, hlo] with t hp hlo'
    change 1 - e t / g t ≤ _
    simpa only [sub_div, div_self hp.1.ne'] using
      div_le_div_of_nonneg_right hlo' hp.1.le
  · filter_upwards [hpos, hd.eventually (gt_mem_nhds zero_lt_one),
      hstep, hlast] with t hp hd' hs hl
    have hu := finite (w t) i n (add_nonneg hp.1.le hp.2.1) hp.2.2 hd'.le hs hl
    refine (div_le_div_of_nonneg_right hu hp.1.le).trans ?_
    change _ ≤ (1 + n * d t) * (1 + e t / g t) + d t ^ n / g t * U
    rw [add_div, mul_div_assoc, add_div, div_self hp.1.ne']
    exact le_of_eq (by ring)

/-- A single error bound works for every admissible fixed-site configuration.
The window limits on the right are supplied by two applications of window.
The set of admissible labels may vary with the scale. -/
theorem pinned {ι : Type*} (admissible : α → Set ι) (price charge : α → ι → ℝ)
    {w v : α → ℝ}
    (hw : Tendsto (fun t => w t / g t) l (𝓝 1))
    (hv : Tendsto (fun t => v t / g t) l (𝓝 1))
    (hd : Tendsto d l (𝓝 0)) (he : Tendsto (fun t => e t / g t) l (𝓝 0))
    (hpos : ∀ᶠ t in l, 0 < g t ∧ 0 ≤ d t ∧ 0 ≤ v t)
    (bounds : ∀ᶠ t in l, ∀ y ∈ admissible t,
      |price t y - w t| ≤ e t ∧ charge t y ≤ price t y + e t ∧
        price t y - charge t y ≤ d t * v t + e t) :
    ∃ err : α → ℝ, Tendsto err l (𝓝 0) ∧
      ∀ᶠ t in l, ∀ y ∈ admissible t, |charge t y / g t - 1| ≤ err t := by
  let err := fun t => |w t / g t - 1| + d t * (v t / g t) + 2 * (e t / g t)
  refine ⟨err, ?_, ?_⟩
  · have H := (((hw.sub (tendsto_const_nhds (x := (1 : ℝ)))).abs).add
      (hd.mul hv)).add (he.const_mul 2)
    simp only [sub_self, abs_zero, zero_mul, mul_zero, add_zero] at H
    exact H
  · filter_upwards [hpos, bounds] with t hp hb
    intro y hy
    obtain ⟨hnear, hup, hlo⟩ := hb y hy
    have hu := div_le_div_of_nonneg_right hup hp.1.le
    have hl := div_le_div_of_nonneg_right hlo hp.1.le
    have h₁ := div_le_div_of_nonneg_right (abs_le.mp hnear).1 hp.1.le
    have h₂ := div_le_div_of_nonneg_right (abs_le.mp hnear).2 hp.1.le
    rw [add_div] at hu
    rw [sub_div, add_div, mul_div_assoc] at hl
    rw [neg_div, sub_div] at h₁
    rw [sub_div] at h₂
    have hnn := mul_nonneg hp.2.1 (div_nonneg hp.2.2 hp.1.le)
    have h₃ := le_abs_self (w t / g t - 1)
    have h₄ := neg_le_abs (w t / g t - 1)
    unfold err
    exact abs_le.mpr ⟨by linarith only [hl, h₁, h₄], by linarith only [hu, h₂, h₃, hnn]⟩

end FourIteration
