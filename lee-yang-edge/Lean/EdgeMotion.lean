import EdgeMain
import EdgeEnvelope

open Real Set Filter Topology
noncomputable section
namespace Edge

/-- Finite Xu inequality on the squared tangent, written as exp Q - 1. -/
theorem motion_cost {z a b g : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 1)
    (gap : g = 1-exp (-a)) (move : exp z * (exp a - 1) ≤ exp b - 1) :
    g*z ≤ b-a := by
  have h : exp (g*z) ≤ 1-g+g*exp z := by
    have x := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(g*z)))
      (sub_nonneg.mpr hg')
    have y := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (z-g*z)) hg
    rw [exp_sub] at y
    rw [exp_neg] at x
    have h0 : 1 ≤ (1-g+g*exp z) / exp (g*z) := by
      simp only [div_eq_mul_inv] at *
      linarith
    simpa using (le_div_iff₀ (exp_pos (g*z))).mp h0
  apply Real.exp_le_exp.mp
  rw [exp_sub,le_div_iff₀ (exp_pos a)]
  apply (mul_le_mul_of_nonneg_right h (exp_pos a).le).trans
  have g' : g * exp a = exp a - 1 := by
    rw [gap,sub_mul,← exp_add];simp
  linarith [congrArg (· * exp z) g']

theorem strict_displacement {q s c g : ℝ} {Q : ℝ → ℝ}
    (hs : Optimal (pressure Q) q s) (hc : 0 < c)
    (hg : 0 < g) (hg' : g ≤ 1) (gap : g = 1-exp (-(Q s)))
    (xu : ∀ᶠ t : ℝ in 𝓝[>] 0,
      exp (c*t)*(exp (Q s)-1) ≤ exp (Q (bond (X s-t)))-1) :
    c*s/6*g ≤ q-s ∧ s < q := by
  let f (z : ℝ) := 6*z-6*q*v z
  have hp := hs.1.1
  have dx : HasDerivAt f (6-6*q/s) (X s) := by
    have e := ((hasDerivAt_id' (X s)).const_mul 6).sub ((deriv_v (X_pos hs.1)).const_mul (6*q))
    rw [bond_X hs.1.2] at e
    simpa [div_eq_mul_inv, f, Pi.sub_def] using e
  have dm : HasDerivAt (fun t => X s-t) (-1) (0:ℝ) := (hasDerivAt_id' _).const_sub _
  have df : HasDerivAt (fun t => f (X s-t)) ((6-6*q/s)*(-1)) 0 :=
    (show HasDerivAt f (6-6*q/s) (X s-0) by simpa using dx).comp
      (h := fun t => X s - t) 0 dm
  have lim := (hasDerivAt_iff_tendsto_slope_zero.mp df).mono_left (nhdsGT_le_nhdsNE _)
  have low : c*g ≤ (6-6*q/s)*(-1) := by
    apply ge_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (X_pos hs.1)), xu] with t ht hu move
    change 0 < t at ht
    change t < X s at hu
    have d := motion_cost hg.le hg' gap move
    have h := hs.2 _ (sub_pos.mpr hu)
    unfold pressure at h
    rw [bond_X hs.1.2, v_X hs.1] at h
    simp only [zero_add, sub_zero, smul_eq_mul, inv_mul_eq_div]
    rw [le_div_iff₀ ht]
    unfold f
    rw [v_X hs.1]
    linarith
  apply lower_shift (d:=c*s*g) (gp:=g) (mul_pos hc hp) hg le_rfl le_rfl
  have e := mul_le_mul_of_nonneg_right low hp.le
  linarith [div_mul_cancel₀ (6*q) hp.ne']

/-- If the physical cost is flat to first order, the optimizer is fixed. -/
theorem fixed_at_flat {q s : ℝ} {Q : ℝ → ℝ}
    (hq : q ∈ Ioo (0:ℝ) 1) (hq' : 1/3 < q)
    (hs : Optimal (pressure Q) q s) (hc : ConvexOn ℝ (Ioi 0) (pressure Q))
    (flat : HasDerivAt (fun z => Q (bond z)) 0 (X q)) : s=q := by
  apply fixed_right hq hs hc hq'
  have df : HasDerivAt (pressure Q) ((6*q-2)/q) (X q) := by
    have e := (((hasDerivAt_id' (X q)).const_mul 6).sub flat).sub
      ((deriv_v (X_pos hq)).const_mul 2)
    rw [bond_X hq.2] at e
    convert e using 1
    have := hq.1
    field_simp
    ring
  intro y hy
  exact chord _ _ hc (X_pos hq) hy (fun _ _ _ => le_rfl) df

end Edge
