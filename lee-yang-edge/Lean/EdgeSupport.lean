import EdgeRate
open Real Set Filter Topology
noncomputable section
namespace Edge

theorem support_exists {F : ℝ → ℝ} {q : ℝ}
    (hc : ConvexOn ℝ (Ioi 0) F) (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ m, Support F q m := by
  let z := X q
  have hz : 0 < z := X_pos hq
  let A := (fun x => (F z-F x)/(z-x)) '' Ioo 0 z
  have hn : A.Nonempty := ⟨_, z/2, ⟨by linarith, by linarith⟩, rfl⟩
  have up : ∀ w : ℝ, z < w → ∀ u ∈ A, u ≤ (F w-F z)/(w-z) := by
    rintro w hw _ ⟨x,hx,rfl⟩
    exact hc.slope_mono_adjacent hx.1 (hz.trans hw) hx.2 hw
  have hb : BddAbove A := ⟨_, up (z+1) (by linarith)⟩
  refine ⟨sSup A, ?_⟩
  intro y hy
  change sSup A * (y-z) ≤ F y - F z
  rcases lt_trichotomy y z with h|h|h
  · have u := le_csSup hb (show (F z-F y)/(z-y) ∈ A from ⟨y,⟨hy,h⟩,rfl⟩)
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp u]
  · simp [h]
  · exact (le_div_iff₀ (sub_pos.mpr h)).mp (csSup_le hn (up _ h))

theorem nonnegative_excess {Q : ℝ → ℝ} {q m : ℝ}
    (anti : AntitoneOn Q (Ioo 0 1)) (hq : q ∈ Ioo (0:ℝ) 1)
    (hs : Support (pressure Q) q m) :
    (6*q-2)/q ≤ m := by
  let x := X q
  have hx : 0 < x := X_pos hq
  let f (z : ℝ) := 6*z-2*v z
  have df : HasDerivAt f ((6*q-2)/q) x := by
    have e := ((hasDerivAt_id' x).const_mul 6).sub ((deriv_v hx).const_mul 2)
    have h : bond x = q := bond_X hq.2
    rw [h] at e
    convert e using 1
    have := hq.1
    field_simp
  have ltlim := (hasDerivAt_iff_tendsto_slope_zero.mp df).mono_left (nhdsLT_le_nhdsNE _)
  apply le_of_tendsto ltlim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioi_mem_nhds (show -x < 0 by linarith))] with t ht hu
  change t < 0 at ht
  change -x < t at hu
  have ht' : 0 < x+t := by linarith
  have hl : bond (x+t) ≤ q := by
    rw [← bond_X hq.2] -- rewrite only the right occurrence up to definitional equality
    exact sub_le_sub_left (Real.exp_le_exp.mpr (by change -x ≤ -(x+t); linarith)) _
  have a := anti (bond_mem ht') hq hl
  have h := hs _ ht'
  unfold pressure at h
  rw [bond_X hq.2] at h
  simp only [smul_eq_mul, inv_mul_eq_div]
  apply (div_le_iff_of_neg ht).mpr
  change m*t ≤ 6*(x+t) - 2*v (x+t) - (6*x - 2*v x)
  change m*(x+t-x) ≤ 6*(x+t)-Q (bond (x+t))-2*v (x+t) - (6*x-Q q-2*v x) at h
  linarith

theorem choose_support {Q : ℝ → ℝ} {q : ℝ}
    (hc : ConvexOn ℝ (Ioi 0) (pressure Q)) (hq : q ∈ Ioo (0:ℝ) 1)
    (anti : AntitoneOn Q (Ioo 0 1)) :
    ∃ M, 0 ≤ M ∧ Support (pressure Q) q ((6*q-2)/q + M) := by
  obtain ⟨m, hm⟩ := support_exists hc hq
  exact ⟨m-(6*q-2)/q,sub_nonneg.mpr (nonnegative_excess anti hq hm),by simpa using hm⟩
end Edge
