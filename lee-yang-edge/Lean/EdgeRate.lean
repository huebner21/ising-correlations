import EdgeOptimizer
open Real Set Filter Topology
noncomputable section
namespace Edge

/-- Increase in the rate from moving the optimizer off the diagonal. -/
def gain (F : ℝ → ℝ) (q s : ℝ) :=
  F (X q) - (6*q-2) * V q - (F (X s) - (6*q-2) * V s)

def pressure (Q : ℝ → ℝ) (x : ℝ) := 6*x-Q (bond x)-2*v x

lemma gain_identity {q s : ℝ} (Q : ℝ → ℝ) (hq : q ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    gain (pressure Q) q s = Q s - 6 * D q s - Q q := by
  rw [gain, pressure,pressure,bond_X hq.2,bond_X hs.2,v_X hq,v_X hs,D_X hq hs]
  ring

/-- Passing from the variational problem in the probability to the convex one. -/
theorem optimizing {q s : ℝ} (Q : ℝ → ℝ) (hq : q ∈ Ioo (0:ℝ) 1)
    (hs : s ∈ Ioo (0:ℝ) 1) (maximum : ∀ t ∈ Ioo (0:ℝ) 1,
      Q t - 6 * D q t ≤ Q s - 6 * D q s) : Optimal (pressure Q) q s := by
  refine ⟨hs, ?_⟩
  intro x hx
  have h := maximum _ (bond_mem hx)
  have he := gain_identity Q hq (bond_mem hx)
  have hd := gain_identity Q hq hs
  unfold gain at he hd
  rw [← v_X (bond_mem hx), X_bond] at he
  linarith

variable {F Q : ℝ → ℝ} {a M q s g : ℝ}

theorem left_of_diag (hq : q ∈ Ioo (0:ℝ) 1) (hs : s ∈ Ioo (0:ℝ) 1)
    (anti : AntitoneOn Q (Ioo 0 1)) (h : 0 ≤ gain (pressure Q) q s) : s ≤ q := by
  rw [gain_identity _ hq hs] at h
  by_contra! hlt
  have hh : q < s := hlt
  linarith [D_lower hq hs, anti hq hs hh.le, sq_pos_of_ne_zero (sub_ne_zero.mpr hh.ne)]

theorem fixed_right (hq : q ∈ Ioo (0:ℝ) 1) (hs : Optimal F q s)
    (hc : ConvexOn ℝ (Ioi 0) F) (hq' : 1/3 < q)
    (h : Support F q ((6*q-2)/q)) : s = q := by
  have low := hs.separation hc hq' hq
  have high := support_bound (m:=0) hq hs.1 (by simpa using h) hq'
  by_contra ne
  have m := mul_pos (show 0 < (6*q-2)/2 by linarith) (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
  nlinarith [mul_nonneg (show 0 ≤ (6*q-2)/2 by linarith) (sq_nonneg (q-s))]

/-- The diagonal support can have an error of order speed. This estimate squares it. -/
theorem comparison (hq : q ∈ Ioo (0:ℝ) 1) (hs : Optimal F q s)
    (hc : ConvexOn ℝ (Ioi 0) F) (hq' : 1/3 < q)
    (ha : 0 < a) (haq : a ≤ (6*q-2)/2) (left : s ≤ q)
    (h : Support F q ((6*q-2)/q + M)) (hm : 0 ≤ M) :
    a * (q-s)^2 ≤ gain F q s ∧
    2*a*(q-s) ≤ M/(1-q) ∧
    gain F q s ≤ (M/(1-q))^2 / (4*a) := by
  have low := hs.separation hc hq' hq
  have high := support_bound hq hs.1 h hq'
  have step := mul_le_mul_of_nonneg_left (X_control hs.1 hq left) hm
  have b : M*((q-s)/(1-q)) = M/(1-q)*(q-s) := by ring
  rw [b] at step
  unfold gain
  have lo := mul_le_mul_of_nonneg_right haq (sq_nonneg (q-s))
  have L : a * (q-s)^2 ≤ F (X q)-(6*q-2)*V q - (F (X s)-(6*q-2)*V s) := by
    linarith
  refine ⟨L,?_,?_⟩
  · rcases left.eq_or_lt with he|hl
    · rw [he, sub_self, mul_zero]; exact div_nonneg hm (sub_pos.mpr hq.2).le
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hl)
    linarith only [L,high,lo,step]
  · apply (le_div_iff₀ (by positivity : 0 < 4*a)).mpr
    have H : F (X q)-(6*q-2)*V q - (F (X s)-(6*q-2)*V s) ≤
        M/(1-q)*(q-s)-a*(q-s)^2 := by linarith only [high,lo,step]
    linarith only [mul_le_mul_of_nonneg_right H ha.le, sq_nonneg (M/(1-q)-2*a*(q-s))]

theorem shift_gain_power {C : ℝ}
    (hq : q ∈ Ioo (0:ℝ) 1) (hs : Optimal F q s)
    (hc : ConvexOn ℝ (Ioi 0) F) (hq' : 1/3 < q)
    (ha : 0 < a) (haq : a ≤ (6*q-2)/2) (left : s ≤ q)
    (h : Support F q ((6*q-2)/q + M)) (hm : 0 ≤ M)
    (hg : 0 ≤ g) (speed : M/(1-q) ≤ C*g^((8:ℝ)/15)) :
    q-s ≤ (C/(2*a))*g^((8:ℝ)/15) ∧
    a*(q-s)^2 ≤ gain F q s ∧ gain F q s ≤ C^2/(4*a)*g^((16:ℝ)/15) := by
  obtain ⟨lo,sh,hi⟩ := comparison hq hs hc hq' ha haq left h hm
  refine ⟨?_, lo, hi.trans ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith
  have h0 := div_nonneg hm (sub_pos.mpr hq.2).le
  have he := pow_le_pow_left₀ h0 speed 2
  rw [mul_pow, ← Real.rpow_mul_natCast hg] at he
  rw [div_mul_eq_mul_div]
  norm_num at he
  apply div_le_div_of_nonneg_right _ (by positivity)
  convert he using 3

/-- Xu's nonzero lower slope at the optimizing point gives the strict direction. -/
theorem lower_shift {d c gp : ℝ} (hc : 0 < c) (hg : 0 < g)
    (order : g ≤ gp) (xu : c*gp ≤ d) (opt : d ≤ 6*(q-s)) :
    c/6*g ≤ q-s ∧ s < q := by
  have m := mul_le_mul_of_nonneg_left order hc.le
  constructor <;> linarith [mul_pos hc hg]

end Edge

