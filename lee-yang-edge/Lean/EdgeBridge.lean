import EdgeRate
import EdgeMoment
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
A supporting line for the convex temperature objective gives the
supporting quadratic needed by the finite-moment proof. This avoids
having to pick a differentiability point of the limiting edge.
-/

open Real Set EdgeMoment
noncomputable section
namespace Edge

def temp (a : ℝ) : ℝ := log (1 + exp a)
def logistic (a : ℝ) : ℝ := exp a / (1 + exp a)

theorem temp_pos (a : ℝ) : 0 < temp a := log_pos (by linarith [exp_pos a])

theorem v_temp (a : ℝ) : v (temp a) = a := by
  simp [v, temp, exp_log (show 0 < 1+exp a by positivity)]

theorem bond_temp (a : ℝ) : bond (temp a) = logistic a := by
  unfold temp bond logistic
  rw [exp_neg, exp_log (by positivity)]
  field_simp
  ring

theorem temp_V {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : temp (V q) = X q := by
  have hex : 0 < exp (X q) - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (X_pos hq))
  rw [← v_X hq, temp, v, exp_log hex, add_sub_cancel, log_exp]

theorem logistic_V {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) : logistic (V q) = q := by
  rw [← bond_temp, temp_V hq, bond_X hq.2]

theorem deriv_temp (a : ℝ) : HasDerivAt temp (logistic a) a := by
  exact ((hasDerivAt_exp a).const_add 1).log (by dsimp; positivity)

theorem deriv_logistic (a : ℝ) :
    HasDerivAt logistic (exp a / (1+exp a)^2) a := by
  convert (hasDerivAt_exp a).fun_div ((hasDerivAt_exp a).const_add 1)
    (by dsimp; positivity) using 1
  dsimp
  ring

private theorem inc {f f' : ℝ → ℝ} {a b : ℝ} (h : a ≤ b)
    (hf : ∀ t, HasDerivAt f (f' t) t)
    (hp : ∀ t, a ≤ t → 0 ≤ f' t) : f a ≤ f b := by
  have hd : Differentiable ℝ f := fun t => (hf t).differentiableAt
  have hm : MonotoneOn f (Ici a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _) hd.continuous.continuousOn hd.differentiableOn
    intro t ht
    rw [(hf t).deriv]
    exact hp t (interior_subset ht)
  exact hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h) h

theorem logistic_control {a b : ℝ} (h : a ≤ b) :
    logistic a ≤ logistic b ∧ logistic b ≤ logistic a + (b-a)/4 := by
  refine ⟨inc h deriv_logistic (by intros; positivity), ?_⟩
  have hd (t : ℝ) : HasDerivAt (fun z => z/4 - logistic z)
      (1/4 - exp t/(1+exp t)^2) t :=
    ((hasDerivAt_id' t).div_const 4).sub (deriv_logistic t)
  have hc : ∀ t : ℝ, a ≤ t → 0 ≤ 1/4 - exp t/(1+exp t)^2 := by
    intro t _
    rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (1-exp t)]
  have hi := inc h hd hc
  linarith

theorem temp_control {a b : ℝ} (h : a ≤ b) :
    logistic a * (b-a) ≤ temp b - temp a ∧
    temp b - temp a ≤ logistic a * (b-a) + (b-a)^2/8 := by
  have hd (t : ℝ) : HasDerivAt (fun z => temp z - logistic a * z)
      (logistic t - logistic a) t := by
    simpa using (deriv_temp t).sub ((hasDerivAt_id' t).const_mul (logistic a))
  have hd' (t : ℝ) : HasDerivAt (fun z => (z-a)^2/8 - (temp z - logistic a*z))
      ((t-a)/4 - (logistic t - logistic a)) t := by
    convert ((((hasDerivAt_id' t).sub_const a).pow 2).div_const 8).sub (hd t) using 1
    norm_num
    ring
  have hi := inc h hd (fun t ht => sub_nonneg.mpr (logistic_control ht).1)
  have hi' := inc h hd' (fun t ht => by linarith [(logistic_control ht).2])
  constructor <;> linarith

/-- Turn the pressure support into a semiconcave bound with the exact
coefficient 3/4. The temperature change is in log odds. -/
theorem support_quadratic {Q : ℝ → ℝ} {q M d : ℝ}
    (hq : q ∈ Ioo (0:ℝ) 1) (hq' : 1/3 < q)
    (h : Support (pressure Q) q ((6*q-2)/q + M)) (hm : 0 ≤ M) (hd : 0 ≤ d) :
    Q (logistic (V q + d)) ≤ Q q - q*M*d + (3/4)*d^2 := by
  have hs := h _ (temp_pos (V q+d))
  rw [pressure, pressure, bond_temp, bond_X hq.2, v_temp, v_X hq] at hs
  have ht := temp_control (le_add_of_nonneg_right hd : V q ≤ V q + d)
  rw [add_sub_cancel_left, logistic_V hq, temp_V hq] at ht
  have hq0 := hq.1
  have he : (6*q-2)/q = 6 - 2/q := by field_simp
  rw [he] at hs
  have hm' := mul_le_mul_of_nonneg_left ht.1 hm
  have hu := mul_le_mul_of_nonneg_left ht.2 (show 0 ≤ 2/q by positivity)
  have e : (2/q) * (q*d + d^2/8) = 2*d + (2/q)*d^2/8 := by field_simp
  rw [e] at hu
  have hq2 : 2/q ≤ 6 := by rw [div_le_iff₀ hq0]; linarith
  linarith only [hs, hm', hu, mul_le_mul_of_nonneg_right hq2 (sq_nonneg d)]


/-- The factor on the speed depends only on the exponent parameter r, the
field constant U and the lower bound e for the first moment. -/
def speedConst (r U e : ℝ) : ℝ :=
  (301 + 3*rowConst U e ((1+3*r)/2)*(loss r)^((3+3*r)/2)) *
    (1 + 1/((1+r)/2-8/15))

/-- The endpoint b is the end of the disordered part of the interval.
The bound at b charges the true cost at the full endpoint, so it remains
valid when the interval has been stopped at the critical point. -/
theorem support_power {Q : ℝ → ℝ} {q M g r U e b : ℝ}
    (hq : q ∈ Ioo (0:ℝ) 1) (hq' : 1/3 < q)
    (h : Support (pressure Q) q ((6*q-2)/q + M)) (hm : 0 ≤ M)
    (hg : 0 < g) (hg1 : g ≤ 1) (hr : 1/15 < r) (hr1 : r ≤ 1/3)
    (hu : 0 ≤ U) (he : 0 < e) (hab : V q ≤ b) (hcut : b ≤ V q + width g r)
    (approx : ∀ n : ℕ, 2 ≤ n → ∃ f f' : ℝ → ℝ,
      Q q ≤ f (V q) ∧ f b ≤ Q (logistic (V q + width g r)) + 3 * log (32*n)/n ∧
      (∀ u ∈ Icc (V q) b, HasDerivWithinAt f (f' u) (Icc (V q) b) u) ∧
      (∀ u ∈ Ico (V q) b, Nonempty (Row g ((1+3*r)/2) U e n (f' u)))) :
    q*M ≤ speedConst r U e * g ^ ((8:ℝ)/15) :=
  power_speed hg hg1 hr hr1 hu he hab hcut
    (support_quadratic hq hq' h hm (width_pos hg hg1).le) approx



/-- The order bounds at the original coupling together with pressure
convexity control both the maximizing shift and the variational gain.
Here z gives a uniform lower bound on 1-q and a on (6*q-2)/2. -/
theorem row_comparison {Q : ℝ → ℝ} {q M t a z g r U e b : ℝ}
    (hq : q ∈ Ioo (0:ℝ) 1) (hq' : 1/3 < q)
    (h : Support (pressure Q) q ((6*q-2)/q + M)) (hm : 0 ≤ M)
    (hs : Optimal (pressure Q) q t) (hc : ConvexOn ℝ (Ioi 0) (pressure Q))
    (left : t ≤ q) (ha : 0 < a) (haq : a ≤ (6*q-2)/2)
    (hz : 0 < z) (hqz : q ≤ 1-z)
    (hg : 0 < g) (hg1 : g ≤ 1) (hr : 1/15 < r) (hr1 : r ≤ 1/3)
    (hu : 0 ≤ U) (he : 0 < e) (hab : V q ≤ b) (hcut : b ≤ V q + width g r)
    (approx : ∀ n : ℕ, 2 ≤ n → ∃ f f' : ℝ → ℝ,
      Q q ≤ f (V q) ∧ f b ≤ Q (logistic (V q + width g r)) + 3 * log (32*n)/n ∧
      (∀ u ∈ Icc (V q) b, HasDerivWithinAt f (f' u) (Icc (V q) b) u) ∧
      (∀ u ∈ Ico (V q) b, Nonempty (Row g ((1+3*r)/2) U e n (f' u)))) :
    q-t ≤ (3*speedConst r U e/z/(2*a))*g^((8:ℝ)/15) ∧
    a*(q-t)^2 ≤ gain (pressure Q) q t ∧
    gain (pressure Q) q t ≤ (3*speedConst r U e/z)^2/(4*a)*g^((16:ℝ)/15) := by
  have hp := support_power hq hq' h hm hg hg1 hr hr1 hu he hab hcut approx
  apply shift_gain_power hq hs hc hq' ha haq left h hm hg.le
  apply (div_le_div_of_nonneg_left hm hz (show z ≤ 1-q by linarith)).trans
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (by linarith only [hp, mul_le_mul_of_nonneg_right hq'.le hm]) hz.le

end Edge
