import EdgeGeometry
open Real Set Filter Topology
noncomputable section
namespace Edge

/-- Turn a one-sided differential bound along the chord into a global support. -/
theorem chord (F f : ℝ → ℝ) {x y m : ℝ}
    (hc : ConvexOn ℝ (Ioi 0) F) (hx : 0 < x) (hy : 0 < y)
    (dom : ∀ t : ℝ, 0 < t → t < 1 → f (x+t*(y-x)) - f x ≤ F (x+t*(y-x)) - F x)
    (der : HasDerivAt f m x) :
    m * (y-x) ≤ F y - F x := by
  have dt : HasDerivAt (fun t : ℝ => x+t*(y-x)) (y-x) 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (y-x)).const_add x)
  have df : HasDerivAt (fun t : ℝ => f (x+t*(y-x))) (m*(y-x)) 0 :=
    (show HasDerivAt f m (x+0*(y-x)) by simpa using der).comp (h := fun t => x+t*(y-x)) 0 dt
  have lim := (hasDerivAt_iff_tendsto_slope_zero.mp df).mono_left (nhdsGT_le_nhdsNE _)
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht'
  change 0 < t at ht
  change t < 1 at ht'
  have j := hc.2 (show x ∈ Ioi (0:ℝ) from hx) hy (sub_nonneg.mpr ht'.le) ht.le
    (show 1-t+t=1 by ring)
  simp only [smul_eq_mul] at j
  rw [show (1-t)*x+t*y=x+t*(y-x) by ring] at j
  simp only [zero_add, zero_mul, add_zero, smul_eq_mul, inv_mul_le_iff₀ ht]
  linarith [dom t ht ht']

/-- The subgradient condition for the optimizer, in the temperature coordinate. -/
def Optimal (F : ℝ → ℝ) (q s : ℝ) : Prop :=
  s ∈ Ioo (0:ℝ) 1 ∧ ∀ x : ℝ, 0 < x →
    F (X s) - (6*q-2) * V s ≤ F x - (6*q-2) * v x

def Support (F : ℝ → ℝ) (s m : ℝ) : Prop :=
  ∀ y : ℝ, 0 < y → m*(y-X s) ≤ F y - F (X s)

variable {F : ℝ → ℝ} {q r s t : ℝ}

theorem Optimal.support (h : Optimal F q s) (hc : ConvexOn ℝ (Ioi 0) F) :
    Support F s ((6*q-2)/s) := by
  intro y hy
  have hx := X_pos h.1
  apply chord F (fun a => (6*q-2)*v a) hc hx hy
  · intro l hl hl'
    have hpos : 0 < X s + l*(y-X s) := by nlinarith
    rw [v_X h.1]
    linarith [h.2 _ hpos]
  · have hh := (deriv_v hx).const_mul (6*q-2)
    rw [bond_X h.1.2] at hh
    simpa [div_eq_mul_inv] using hh

theorem support_bound {m : ℝ} (hs : s ∈ Ioo (0:ℝ) 1) (ht : t ∈ Ioo (0:ℝ) 1)
    (h : Support F s ((6*q-2)/s + m)) (hq : 1/3 < q) :
    (6*q-2)/2 * (s-t)^2 + m * (X t - X s) ≤
      (F (X t)-(6*q-2)*V t) - (F (X s)-(6*q-2)*V s) := by
  have hp := hs.1
  have hq' : 0 < 6*q-2 := by linarith
  have d := D_lower hs ht
  rw [D_X hs ht] at d
  have hcoef : 6*q-2 ≤ (6*q-2)/s := (le_div_iff₀ hp).mpr
    (mul_le_of_le_one_right hq'.le hs.2.le)
  have hd := mul_le_mul hcoef d (by positivity) (by positivity)
  have e : (6*q-2)/s * s = 6*q-2 := div_mul_cancel₀ _ hp.ne'
  linarith only [h _ (X_pos ht),hd,congrArg (· * (V t - V s)) e]

theorem Optimal.separation (h : Optimal F q s) (hc : ConvexOn ℝ (Ioi 0) F)
    (hq : 1/3 < q) (ht : t ∈ Ioo (0:ℝ) 1) :
    (6*q-2)/2 * (s-t)^2 ≤
      (F (X t)-(6*q-2)*V t) - (F (X s)-(6*q-2)*V s) := by
  simpa using support_bound (m:=0) h.1 ht (by simpa using h.support hc) hq

theorem Optimal.unique (h : Optimal F q s) (k : Optimal F q t)
    (hc : ConvexOn ℝ (Ioi 0) F) (hq : 1/3 < q) : s=t := by
  have b := h.separation hc hq k.1
  have d := k.2 _ (X_pos h.1)
  rw [v_X h.1] at d
  by_contra hn
  have a : 0 < (6*q-2)/2 := by linarith
  have c := mul_pos a (sq_pos_of_ne_zero (sub_ne_zero.mpr hn))
  linarith

theorem Optimal.ordered (h : Optimal F q s) (k : Optimal F r t) (hqr : q < r) :
    s ≤ t := by
  by_contra! hst
  have e := h.2 _ (X_pos k.1)
  have d := k.2 _ (X_pos h.1)
  rw [v_X k.1] at e
  rw [v_X h.1] at d
  nlinarith [mul_pos (sub_pos.mpr hqr) (sub_pos.mpr (V_strict k.1 h.1 hst))]

theorem Optimal.lipschitz (h : Optimal F q s) (k : Optimal F r t)
    (hc : ConvexOn ℝ (Ioi 0) F) (hq : 1/3 < q) (hqr : q < r) :
    s ≤ t ∧ t/s ≤ (6*r-2)/(6*q-2) ∧ t-s ≤ 6/(6*q-2) * (r-q) := by
  have hp := h.1.1
  have ht := k.1.1
  have ha : 0 < 6*q-2 := by linarith
  have hb : 0 < 6*r-2 := by linarith
  have hst := h.ordered k hqr
  have e : (6*q-2)*t ≤ (6*r-2)*s := by
    rcases hst.eq_or_lt with he|hl
    · rw [he]; nlinarith
    have d := h.support hc _ (X_pos k.1)
    have g := k.support hc _ (X_pos h.1)
    have m : (6*q-2)/s ≤ (6*r-2)/t := by
      apply le_of_mul_le_mul_right _ (sub_pos.mpr (X_strict h.1 k.1 hl))
      linarith
    exact (div_le_div_iff₀ hp ht).mp m
  refine ⟨hst, (div_le_div_iff₀ hp ha).mpr (by linarith), ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ ha]
  nlinarith [h.1.2]

end Edge

