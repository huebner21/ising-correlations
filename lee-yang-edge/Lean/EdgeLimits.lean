import EdgeAngle
import EdgeWindow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
The sequence limits of the finite-order comparison.

Here a n is the squared Lee–Yang angle at the grid point indexed by n.
The two inputs for a single row are quantitative bounds on the logarithm
of the probability. The converse is proved for every sequence, including
ones that have no limiting value of n * a n / log n.
-/

open Real Filter Topology
noncomputable section
namespace EdgeLimits

variable {a f d u : ℕ → ℝ} {C c : ℝ}

/-- Divide the additive error by the squared angle before taking a limit. -/
theorem relative_limit (ha : Tendsto a atTop (𝓝 0))
    (hp : ∀ᶠ n : ℕ in atTop, 0 < a n)
    (hu : ∀ᶠ n : ℕ in atTop, |f n - a n| ≤ C * (a n * (a n)^((1:ℝ)/15) + u n / n))
    (ht : Tendsto (fun n : ℕ => u n / (n * a n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => f n / a n) atTop (𝓝 1) := by
  have powLim : Tendsto (fun n : ℕ => (a n)^((1:ℝ)/15)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1:ℝ)/15 ≠ 0)] using
      ha.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/15))
  have maj : Tendsto (fun n : ℕ => C * ((a n)^((1:ℝ)/15) + u n / (n * a n))) atTop (𝓝 0) := by
    simpa using (powLim.add ht).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ maj
  filter_upwards [hp,hu,eventually_gt_atTop (0:ℕ)] with n hn he hnat
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hnat
  rw [Real.norm_eq_abs, div_sub_one hn.ne',abs_div,abs_of_pos hn]
  exact (div_le_div_of_nonneg_right he hn.le).trans_eq (by field_simp)

/-- The single-entry approximation is sufficient if the exponent
dominates the logarithm of the row index. -/
theorem raw_sufficient (ha : Tendsto a atTop (𝓝 0))
    (hp : ∀ᶠ n : ℕ in atTop, 0 < a n)
    (hu : ∀ᶠ n : ℕ in atTop, |f n - a n| ≤
      C * (a n * (a n)^((1:ℝ)/15) + log (2 * (n:ℝ)) / n))
    (ht : Tendsto (fun n : ℕ => (n:ℝ) * a n / log n) atTop atTop) :
    Tendsto (fun n : ℕ => f n / a n) atTop (𝓝 1) := by
  apply relative_limit (u := fun n : ℕ => log (2 * (n:ℝ))) ha hp hu
  have ht' : Tendsto (fun n : ℕ => 2 * (log n / ((n:ℝ) * a n))) atTop (𝓝 0) := by
    simpa [Pi.inv_def,inv_div] using ht.inv_tendsto_atTop.const_mul 2
  refine squeeze_zero' ?_ ?_ ht'
  · filter_upwards [hp,eventually_ge_atTop (2:ℕ)] with n h hn
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  · filter_upwards [hp,eventually_ge_atTop (2:ℕ)] with n h hn
    have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
    rw [← mul_div_assoc,log_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_right (by linarith [log_le_log (by norm_num) hn']) (by positivity)

/-- A tangent bound for the logarithmic error, with arbitrarily small slope. -/
lemma log_affine (hC : 0 < C) {ε : ℝ} (he : 0 < ε) :
    ∃ L : ℝ, ∀ x : ℝ, 0 ≤ x → C * log (2 + x) ≤ ε * x + L := by
  refine ⟨2 * ε - C - C * log (ε / C), fun x hx => ?_⟩
  have h := Real.log_le_sub_one_of_pos (show 0 < (ε / C) * (2 + x) by positivity)
  rw [Real.log_mul (by positivity) (by positivity)] at h
  have k := mul_le_mul_of_nonneg_left h hC.le
  rw [show C * (ε / C * (2+x) - 1) = ε * (2+x) - C by field_simp] at k
  linarith

/-- Necessity uses only the upper bound on the unshifted probability. -/
theorem raw_necessary (hc : 0 < c) (hC : 0 < C)
    (hp : ∀ᶠ n : ℕ in atTop, 0 < a n)
    (hl : ∀ᶠ n : ℕ in atTop, c * log n - C * log (2 + n * a n) ≤ n * (f n - a n))
    (ht : Tendsto (fun n : ℕ => f n / a n) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => (n:ℝ) * a n / log n) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  let M := max b 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let ε := c / (4 * M)
  have he : 0 < ε := by unfold ε; positivity
  have hid : 4 * ε * M = c := by unfold ε; field_simp
  obtain ⟨L,hL⟩ := log_affine hC he
  have loglim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hp, hl, ht.eventually_le_const (show 1 < 1+ε by linarith),
    loglim.eventually (eventually_gt_atTop 0),
    (loglim.const_mul_atTop hc).eventually (eventually_ge_atTop (2*L))]
    with n hn hb hf hlog hlarge
  have key := mul_le_mul_of_nonneg_left ((div_le_iff₀ hn).mp hf) (Nat.cast_nonneg (α:=ℝ) n)
  have hind := hL (n * a n) (by positivity)
  have hmax : M * log n ≤ n * a n := by
    apply le_of_mul_le_mul_left _ (show 0 < 4 * ε by positivity)
    rw [← mul_assoc,hid]
    linarith
  exact (le_max_left b 1).trans ((le_div_iff₀ hlog).mpr hmax)

/-- Exact convergence criterion for the unnormalised single probability. -/
theorem raw_iff (hc : 0 < c) (hC : 0 < C) (ha : Tendsto a atTop (𝓝 0))
    (hp : ∀ᶠ n : ℕ in atTop, 0 < a n)
    (hu : ∀ᶠ n : ℕ in atTop, |f n - a n| ≤
      C * (a n * (a n)^((1:ℝ)/15) + log (2 * (n:ℝ)) / n))
    (hl : ∀ᶠ n : ℕ in atTop, c * log n - C * log (2 + n * a n) ≤ n * (f n - a n)) :
    Tendsto (fun n : ℕ => f n / a n) atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ => (n:ℝ) * a n / log n) atTop atTop :=
  ⟨raw_necessary hc hC hp hl, raw_sufficient ha hp hu⟩

/-- The same criterion in terms of the angle rather than its square. -/
theorem raw_root_iff (hc : 0 < c) (hC : 0 < C) (ha : Tendsto a atTop (𝓝 0))
    (hp : ∀ᶠ n : ℕ in atTop, 0 < a n)
    (hu : ∀ᶠ n : ℕ in atTop, |f n - a n| ≤
      C * (a n * (a n)^((1:ℝ)/15) + log (2 * (n:ℝ)) / n))
    (hl : ∀ᶠ n : ℕ in atTop, c * log n - C * log (2 + n * a n) ≤ n * (f n - a n))
    (hf : ∀ᶠ n : ℕ in atTop, 0 ≤ f n) :
    Tendsto (fun n : ℕ => √(f n) / √(a n)) atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ => (n:ℝ) * a n / log n) atTop atTop := by
  rw [← raw_iff hc hC ha hp hu hl]
  constructor
  · intro h
    have h' := h.pow 2
    rw [one_pow] at h'
    refine h'.congr' ?_
    filter_upwards [hp,hf] with n hn he
    rw [div_pow, Real.sq_sqrt he, Real.sq_sqrt hn.le]
  · intro h
    have h' := h.sqrt
    rw [Real.sqrt_one] at h'
    refine h'.congr' ?_
    filter_upwards [hf] with n he
    exact Real.sqrt_div he _

/-- The logarithmic cost of matching the two orders tends to zero
relative to the signal whenever that signal diverges. -/
theorem doubled (_hC : 0 < C) (ha : Tendsto a atTop (𝓝 0))
    (hp : ∀ᶠ n : ℕ in atTop, 0 < a n)
    (hu : ∀ᶠ n : ℕ in atTop, |d n - a n| ≤
      C * (a n * (a n)^((1:ℝ)/15) + log (2 + n * a n) / n))
    (ht : Tendsto (fun n : ℕ => (n:ℝ) * a n) atTop atTop) :
    Tendsto (fun n : ℕ => d n / a n) atTop (𝓝 1) := by
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht).const_mul 2
  have maj : Tendsto (fun n : ℕ => 2 * (log (n * a n) / (n * a n))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using h
  apply relative_limit (u := fun n : ℕ => log (2 + n * a n)) ha hp hu
  refine squeeze_zero' ?_ ?_ maj
  · filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
    exact div_nonneg (log_nonneg (by linarith)) (by linarith)
  · filter_upwards [ht.eventually (eventually_ge_atTop 2)] with n hn
    let x := (n:ℝ) * a n
    have hx : 2 ≤ x := hn
    have hxx : 0 < x := by linarith
    have l := Real.log_le_log (show 0 < 2+x by linarith) (show 2+x ≤ x*x by nlinarith)
    rw [Real.log_mul hxx.ne' hxx.ne'] at l
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by change log (2+x) ≤ 2*log x; linarith) hxx.le


open EdgeWindow

/-- This cruder pointwise bound keeps track of the real field used in the
magnetization estimate. -/
lemma W_field_bound {r x : ℝ} (hr : 0 < r) (hx : 0 < x) (h1 : x ≤ 1) :
    W r x / r ≤ 2 * (x + 2/r) := by
  have ht : x^((1:ℝ)/15) ≤ 1 := Real.rpow_le_one hx.le h1 (by norm_num)
  have hl : L r x ≤ 2 + r*x := Real.log_le_self (by positivity)
  apply (div_le_iff₀ hr).mpr
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ hr.ne']
  unfold W
  linarith [mul_le_mul_of_nonneg_left ht (mul_nonneg hr.le hx.le)]

variable {r : ℕ → ℝ}

/-- The window tends to zero even for bounded signal r(n)*a(n).
The order r(n) may be n or 2n with the angle unchanged. -/
theorem W_tendsto (hr : Tendsto r atTop atTop) (ha : Tendsto a atTop (𝓝 0))
    (hp : ∀ᶠ n : ℕ in atTop, 0 < a n) :
    Tendsto (fun n : ℕ => W (r n) (a n)/r n) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => 2 * (a n + 2/r n)) atTop (𝓝 0) := by
    simpa using (ha.add (tendsto_const_nhds.div_atTop (a:=(2:ℝ)) hr)).const_mul 2
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hp,hr.eventually (eventually_gt_atTop 0)] with n hn hi
    exact div_nonneg (W_pos hi.le hn.le).le hi.le
  filter_upwards [hp,ha.eventually_le_const zero_lt_one,hr.eventually (eventually_gt_atTop 0)]
    with n hn hn1 hi
  exact W_field_bound hi hn hn1

theorem shift_tendsto (hr : Tendsto r atTop atTop) (ha : Tendsto a atTop (𝓝 0))
    (hp : ∀ᶠ n : ℕ in atTop, 0 < a n) (B : ℝ) :
    Tendsto (fun n : ℕ => shift (r n) (a n) B) atTop (𝓝 0) := by
  simpa [shift,mul_div_assoc] using ((W_tendsto hr ha hp).const_mul B).sqrt

theorem shift_small (hr : Tendsto r atTop atTop) (ha : Tendsto a atTop (𝓝 0))
    (hp : ∀ᶠ n : ℕ in atTop, 0 < a n) (A B : ℝ) :
    ∀ᶠ n : ℕ in atTop, A*(shift (r n) (a n) B)^((1:ℝ)/7) ≤ 1/2 := by
  have h := ((shift_tendsto hr ha hp B).rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/7))).const_mul A
  rw [Real.zero_rpow (by norm_num : (1:ℝ)/7 ≠ 0), mul_zero] at h
  exact h.eventually_le_const (by norm_num)

/-- The magnetization cost goes to zero at the original order's field, even when
the shift's prefactor is arbitrarily large but fixed. -/
theorem shift_magnetization (hr : Tendsto r atTop atTop) (ha : Tendsto a atTop (𝓝 0))
    (hp : ∀ᶠ n : ℕ in atTop, 0 < a n) {B : ℝ} (hB : 0 < B) :
    Tendsto (fun n : ℕ => shift (r n) (a n) B * (a n + 2/r n)^((-1:ℝ)/3)) atTop (𝓝 0) := by
  have hh : Tendsto (fun n : ℕ => a n + 2/r n) atTop (𝓝 0) := by
    simpa using ha.add (tendsto_const_nhds.div_atTop (a:=(2:ℝ)) hr)
  have h : Tendsto (fun n : ℕ => √(2*B) * (a n + 2/r n)^((1:ℝ)/6)) atTop (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1:ℝ)/6 ≠ 0)] using
      (hh.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/6))).const_mul (√(2*B))
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [hp,hr.eventually (eventually_gt_atTop 0)] with n hn hi
    unfold shift
    positivity
  filter_upwards [hp,ha.eventually_le_const zero_lt_one,hr.eventually (eventually_gt_atTop 0)]
    with n hn hn1 hi
  let x := a n + 2/r n
  have hx : 0 < x := by unfold x; positivity
  have hle : B * W (r n) (a n) / r n ≤ 2 * B * x := by
    rw [mul_div_assoc,mul_comm 2 B,mul_assoc]
    exact mul_le_mul_of_nonneg_left (W_field_bound hi hn hn1) hB.le
  have hshift := Real.sqrt_le_sqrt hle
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*B), Real.sqrt_eq_rpow x] at hshift
  change _ ≤ √(2*B) * x^((1:ℝ)/6)
  rw [show (1:ℝ)/6 = 1/2 + (-1)/3 by norm_num,Real.rpow_add hx,← mul_assoc]
  exact mul_le_mul_of_nonneg_right hshift (by positivity)

end EdgeLimits
