import EdgeEnvelope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Calculus.Deriv.MeanValue

open Real Set Filter Topology
noncomputable section
namespace Edge
variable {Q I p : ℝ → ℝ} {a b c B γ : ℝ}

theorem Envelope.contact (H : Envelope Q I p)
    (hc : c ∈ Ioo (1/3:ℝ) 1) (fixed : p c = c)
    (shift : ∀ᶠ q in 𝓝 c, |p q - q| ≤ B * |q-c|^((4:ℝ)/3)) :
    HasDerivAt p 1 c ∧ HasDerivAt (deriv I) 0 c := by
  have hp : HasDerivAt p 1 c := by
    have d : HasDerivAt (fun q => p q-q) 0 c := by
      rw [hasDerivAt_iff_tendsto_slope]
      apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
      have hh : Tendsto (fun q : ℝ => B * |q-c|^((1:ℝ)/3)) (𝓝[≠] c) (𝓝 0) := by
        have h0 : Tendsto (fun q : ℝ => |q-c|) (𝓝[≠] c) (𝓝 0) := by
          simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[≠] c ≤ 𝓝 c)).sub_const c).abs
        have h1 := (h0.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/3))).const_mul B
        simpa [Real.zero_rpow (by norm_num : (1:ℝ)/3 ≠ 0)] using h1
      refine squeeze_zero' (Eventually.of_forall (fun q => abs_nonneg _)) ?_ hh
      filter_upwards [shift.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with q hq hne
      change q ≠ c at hne
      simp only [Function.comp_apply, slope_def_field, fixed, sub_self, sub_zero, abs_div]
      rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hne))]
      convert hq using 1
      rw [mul_assoc, ← Real.rpow_add_one (abs_pos.mpr (sub_ne_zero.mpr hne)).ne']
      norm_num
    have e := d.add (hasDerivAt_id' c)
    simpa [Pi.add_def] using e
  refine ⟨hp, ?_⟩
  have dv := V_hasDeriv (unit_mem_of_third hc)
  have f := (V_hasDeriv (H.interior c hc)).comp c hp
  rw [fixed] at f
  have h := (f.sub dv).const_mul 6
  simp only [mul_one,sub_self,mul_zero] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [Ioo_mem_nhds hc.1 hc.2] with q hq
  exact (H.deriv_V hq).deriv

/-- A lower power strictly below five forbids even a one-sided O(t^5) upper bound. -/
theorem no_fifth (hγ : γ < 5) {A : ℝ} (ha : 0 < A)
    (low : ∀ᶠ t : ℝ in 𝓝[>] 0, A*t^γ ≤ I (c-t)) :
    ¬ (∀ᶠ t : ℝ in 𝓝[>] 0, I (c-t) ≤ B*t^5) := by
  intro hi
  have hd : 0 < 5-γ := by linarith
  have t0 : Tendsto (fun t : ℝ => B*t^(5-γ)) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    have h' := (h.rpow_const (Or.inr hd.le)).const_mul B
    simpa [Real.zero_rpow hd.ne'] using h'
  obtain ⟨t,ht,hl,hu,hs⟩ := ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and (low.and (hi.and
    (t0.eventually (gt_mem_nhds ha))))).exists
  change 0 < t at ht
  change B*t^(5-γ) < A at hs
  have hn := mul_lt_mul_of_pos_right hs (Real.rpow_pos_of_pos ht γ)
  rw [mul_assoc, ← Real.rpow_add ht, sub_add_cancel, Real.rpow_ofNat] at hn
  linarith

/-- A fourth-order shift estimate below the endpoint would imply a fifth-order
rate bound, by evaluating the envelope derivative at an intermediate point. -/
theorem fourth_forces_fifth (H : Envelope Q I p) (hc : c ∈ Ioo (1/3:ℝ) 1)
    (hzero : I c = 0) (ha : 0 < a) (hb : b < 1) (hB : 0 ≤ B)
    {t : ℝ} (ht : 0 < t) (hl : 1/3 < c-t)
    (mem : ∀ q ∈ Ioo (c-t) c, q ∈ Icc a b ∧ p q ∈ Icc a b)
    (small : ∀ q ∈ Ioo (c-t) c, |p q-q| ≤ B*(c-q)^4) :
    I (c-t) ≤ 6*(1/a+1/(1-b))*B*t^5 := by
  have hsub : Icc (c-t) c ⊆ Ioo (1/3:ℝ) 1 :=
    fun _ h => ⟨hl.trans_le h.1, h.2.trans_lt hc.2⟩
  obtain ⟨q,hq,eq⟩ := exists_hasDerivAt_eq_slope I (fun q => 6*(V (p q)-V q))
    (sub_lt_self c ht) (fun x hx => (H.deriv_V (hsub hx)).continuousAt.continuousWithinAt)
    (fun x hx => H.deriv_V (hsub (Ioo_subset_Icc_self hx)))
  have htq : c-q ≤ t := by linarith [hq.1]
  have hw := (small q hq).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hq.2.le) htq 4) hB)
  have hg := sub_pos.mpr hb
  have hm := (V_interval ha hb (mem q hq).1 (mem q hq).2).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))
  rw [hzero,sub_sub_cancel,eq_div_iff ht.ne'] at eq
  linarith [mul_le_mul_of_nonneg_right (abs_le.mp hm).1 ht.le]

/-- Uniform fourth order contact on a left interval is impossible. -/
theorem no_fourth (H : Envelope Q I p) (hc : c ∈ Ioo (1/3:ℝ) 1) (hz : I c = 0)
    (ha : 0 < a) (hb : b < 1) (hB : 0 ≤ B)
    {A δ : ℝ} (hA : 0 < A) (hd : 0 < δ) (hγ : γ < 5)
    (low : ∀ᶠ t : ℝ in 𝓝[>] 0, A*t^γ ≤ I (c-t))
    (inside : ∀ q ∈ Ioo (c-δ) c, q ∈ Icc a b ∧ p q ∈ Icc a b) :
    ¬ (∀ q ∈ Ioo (c-δ) c, |p q-q| ≤ B*(c-q)^4) := by
  intro small
  apply no_fifth (B:=6*(1/a+1/(1-b))*B) hγ hA low
  have hc' : 0 < c-1/3 := sub_pos.mpr hc.1
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hc')] with t ht hu hv
  change t < δ at hu
  change t < c-1/3 at hv
  have sub : Ioo (c-t) c ⊆ Ioo (c-δ) c := Ioo_subset_Ioo (by linarith) le_rfl
  exact fourth_forces_fifth H hc hz ha hb hB ht (by linarith) (fun q h => inside q (sub h))
    (fun q h => small q (sub h))
end Edge
