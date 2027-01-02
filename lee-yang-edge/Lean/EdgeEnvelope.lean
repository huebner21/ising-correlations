import EdgeRate

open Real Set Filter Topology
noncomputable section
namespace Edge

/-- The probability formulation of the variational problem.
The envelope is supplied as the value at an attained maximizer. -/
structure Envelope (Q I p : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Ioi 0) (pressure Q)
  interior : ∀ q ∈ Ioo (1/3:ℝ) 1, p q ∈ Ioo (0:ℝ) 1
  value : ∀ q ∈ Ioo (1/3:ℝ) 1, I q = Q (p q) - 6 * D q (p q)
  upper : ∀ q ∈ Ioo (1/3:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, Q t - 6 * D q t ≤ I q

variable {Q I p : ℝ → ℝ} {a b q r : ℝ}

lemma unit_mem_of_third (h : q ∈ Ioo (1/3:ℝ) 1) : q ∈ Ioo (0:ℝ) 1 :=
  ⟨by linarith [h.1], h.2⟩

lemma Envelope.optimum (h : Envelope Q I p) (hq : q ∈ Ioo (1/3:ℝ) 1) :
    Optimal (pressure Q) q (p q) := by
  refine optimizing Q (unit_mem_of_third hq) (h.interior q hq) ?_
  intro t ht
  rw [← h.value q hq]
  exact h.upper q hq t ht

lemma Envelope.shift_bound (h : Envelope Q I p)
    (ha : 1/3 < a) (hq : q ∈ Ico a 1) (hr : r ∈ Ico a 1) :
    |p r-p q| ≤ 6/(6*a-2) * |r-q| := by
  have aux : ∀ x ∈ Ico a (1:ℝ), ∀ y ∈ Ico a (1:ℝ), x < y →
      |p y-p x| ≤ 6/(6*a-2) * |y-x| := by
    intro x hx y hy hxy
    have X := h.optimum ⟨ha.trans_le hx.1, hx.2⟩
    have Y := h.optimum ⟨ha.trans_le hy.1, hy.2⟩
    have H := X.lipschitz Y h.convex (ha.trans_le hx.1) hxy
    rw [abs_of_nonneg (sub_nonneg.mpr H.1), abs_of_nonneg (sub_nonneg.mpr hxy.le)]
    exact H.2.2.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith [hx.1]))
      (sub_nonneg.mpr hxy.le))
  rcases lt_trichotomy q r with hqr | hqr | hqr
  · exact aux q hq r hr hqr
  · simp [hqr]
  · rw [abs_sub_comm, abs_sub_comm r q]
    exact aux r hr q hq hqr

theorem Envelope.continuous (h : Envelope Q I p) (hq : q ∈ Ioo (1/3:ℝ) 1) :
    ContinuousAt p q := by
  obtain ⟨l,hl,hql⟩ := exists_between hq.1
  have hp : 0 < 6*l-2 := by linarith
  have hc : 0 < 6/(6*l-2) := by positivity
  apply Metric.continuousAt_iff.mpr
  intro ε he
  refine ⟨min (q-l) (min (1-q) (ε/(6/(6*l-2)))), ?_, ?_⟩
  · exact lt_min (sub_pos.mpr hql) (lt_min (sub_pos.mpr hq.2) (div_pos he hc))
  intro r hr
  rw [Real.dist_eq] at hr ⊢
  obtain ⟨u,v⟩ := lt_min_iff.mp hr
  obtain ⟨w,z⟩ := lt_min_iff.mp v
  have hrl : l < r := by linarith [(abs_lt.mp u).1]
  have hr1 : r < 1 := by linarith [(abs_lt.mp w).2]
  refine (h.shift_bound hl ⟨hql.le,hq.2⟩ ⟨hrl.le,hr1⟩).trans_lt ?_
  rw [mul_comm]
  exact (lt_div_iff₀ hc).mp z

lemma X_hasDeriv (hq : q ∈ Ioo (0:ℝ) 1) : HasDerivAt X (1/(1-q)) q := by
  simpa only [neg_div, neg_neg] using (((hasDerivAt_id' q).const_sub 1).log (sub_pos.mpr hq.2).ne').neg

lemma V_hasDeriv (hq : q ∈ Ioo (0:ℝ) 1) : HasDerivAt V (q⁻¹ + 1/(1-q)) q := by
  exact (Real.hasDerivAt_log hq.1.ne').add (X_hasDeriv hq)

/-- The universal curvature term removed to obtain a supremum of affine functions. -/
def rateBase (q : ℝ) := 6*(X q-q*V q)

lemma rateBase_deriv (hq : q ∈ Ioo (0:ℝ) 1) :
    HasDerivAt rateBase (-(6*V q)) q := by
  have hh := ((X_hasDeriv hq).sub ((hasDerivAt_id' q).mul
    (V_hasDeriv hq))).const_mul 6
  change HasDerivAt rateBase (6*(1/(1-q)-(1*V q+q*(q⁻¹+1/(1-q))))) q at hh
  have hhq := hq.1.ne'
  have hh1 := (sub_pos.mpr hq.2).ne'
  convert hh using 1
  field_simp
  ring

lemma Envelope.chord (h : Envelope Q I p)
    (hq : q ∈ Ioo (1/3:ℝ) 1) (hr : r ∈ Ioo (1/3:ℝ) 1) :
    6 * V (p q) * (r-q) ≤ (I r - rateBase r) - (I q - rateBase q) := by
  have u := h.upper r hr (p q) (h.interior q hq)
  rw [D_X (unit_mem_of_third hr) (h.interior q hq)] at u
  rw [h.value q hq,D_X (unit_mem_of_third hq) (h.interior q hq)]
  unfold rateBase
  linarith

lemma Envelope.slope_bounds (h : Envelope Q I p)
    (hq : q ∈ Ioo (1/3:ℝ) 1) (hr : r ∈ Ioo (1/3:ℝ) 1) (hne : r ≠ q) :
    min (6 * V (p q)) (6 * V (p r)) ≤ slope (I-rateBase) q r ∧
    slope (I-rateBase) q r ≤ max (6 * V (p q)) (6 * V (p r)) := by
  have u := h.chord hq hr
  have w := h.chord hr hq
  rw [slope_def_field]
  simp only [Pi.sub_apply]
  rcases lt_or_gt_of_ne hne with hrq|hqr
  · have hn := sub_neg.mpr hrq
    refine ⟨(min_le_right _ _).trans ((le_div_iff_of_neg hn).mpr ?_),
      ((div_le_iff_of_neg hn).mpr u).trans (le_max_left _ _)⟩
    linarith
  · have hp := sub_pos.mpr hqr
    refine ⟨(min_le_left _ _).trans ((le_div_iff₀ hp).mpr u),
      ((div_le_iff₀ hp).mpr ?_).trans (le_max_right _ _)⟩
    linarith

/-- Envelope theorem. Continuity of the optimizer is proved here from pressure convexity.
There is no differentiability hypothesis on the maximizing temperature or on Q. -/
theorem Envelope.deriv_V (h : Envelope Q I p) (hq : q ∈ Ioo (1/3:ℝ) 1) :
    HasDerivAt I (6*(V (p q)-V q)) q := by
  have ht : Tendsto (fun r => 6 * V (p r)) (𝓝[≠] q) (𝓝 (6 * V (p q))) := by
    have hV := (V_hasDeriv (h.interior q hq)).continuousAt.comp (h.continuous hq)
    exact tendsto_const_nhds.mul (hV.tendsto.mono_left nhdsWithin_le_nhds)
  have hc : Tendsto (fun _ : ℝ => 6 * V (p q)) (𝓝[≠] q) (𝓝 (6 * V (p q))) :=
    tendsto_const_nhds
  have tmin := hc.min ht
  have tmax := hc.max ht
  rw [min_self] at tmin
  rw [max_self] at tmax
  have hg : HasDerivAt (I-rateBase) (6 * V (p q)) q := by
    refine hasDerivAt_iff_tendsto_slope.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tmin tmax ?_ ?_)
    · filter_upwards [self_mem_nhdsWithin,
         mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hq.1 hq.2)] with r hne hr
      exact (h.slope_bounds hq hr (mem_compl_singleton_iff.mp hne)).1
    · filter_upwards [self_mem_nhdsWithin,
         mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hq.1 hq.2)] with r hne hr
      exact (h.slope_bounds hq hr (mem_compl_singleton_iff.mp hne)).2
  rw [mul_sub, sub_eq_add_neg]
  simpa only [sub_add_cancel] using hg.add (rateBase_deriv (unit_mem_of_third hq))

lemma V_logit (hq : q ∈ Ioo (0:ℝ) 1) : V q = log (q/(1-q)) := by
  rw [V,X,Real.log_div hq.1.ne' (sub_pos.mpr hq.2).ne']
  ring

theorem Envelope.derivative (h : Envelope Q I p) (hq : q ∈ Ioo (1/3:ℝ) 1) :
    HasDerivAt I (6*(log (p q/(1-p q)) - log (q/(1-q)))) q := by
  rw [← V_logit (h.interior q hq), ← V_logit (unit_mem_of_third hq)]
  exact h.deriv_V hq

/-- Explicit Lipschitz bound for the logit on a closed interior interval. -/
lemma V_interval (ha : 0 < a) (hb : b < 1)
    (hq : q ∈ Icc a b) (hr : r ∈ Icc a b) :
    |V r - V q| ≤ (1/a + 1/(1-b)) * |r-q| := by
  have aux : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
      |V y - V x| ≤ (1/a + 1/(1-b)) * |y-x| := by
    intro x hx y hy hxy
    have Hx : x ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_le hx.1, hx.2.trans_lt hb⟩
    have Hy : y ∈ Ioo (0:ℝ) 1 := ⟨ha.trans_le hy.1, hy.2.trans_lt hb⟩
    have hlog : log y - log x ≤ (y-x)/a := by
      rw [← Real.log_div Hy.1.ne' Hx.1.ne']
      refine (Real.log_le_sub_one_of_pos (div_pos Hy.1 Hx.1)).trans ?_
      calc
        _ = (y-x)/x := by rw [sub_div, div_self Hx.1.ne']
        _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hxy.le) ha hx.1
    have hX := (X_control Hx Hy hxy.le).trans (div_le_div_of_nonneg_left
      (sub_nonneg.mpr hxy.le) (sub_pos.mpr hb) (sub_le_sub_left hy.2 1))
    rw [abs_of_nonneg (sub_nonneg.mpr (V_strict Hx Hy hxy).le),
      abs_of_nonneg (sub_nonneg.mpr hxy.le), V, V]
    calc
      _ = log y-log x + (X y-X x) := by ring
      _ ≤ _ := (add_le_add hlog hX).trans_eq (by ring)
  rcases lt_trichotomy q r with hqr | hqr | hqr
  · exact aux q hq r hr hqr
  · simp [hqr]
  · rw [abs_sub_comm, abs_sub_comm r q]
    exact aux r hr q hq hqr

/-- On every closed interval in the interior the derivative is Lipschitz. -/
theorem Envelope.derivative_bound (h : Envelope Q I p) (ha : 1/3 < a) (hb : b < 1)
    (hq : q ∈ Icc a b) (hr : r ∈ Icc a b) :
    |deriv I r - deriv I q| ≤
      6 * ((1/p a + 1/(1-p b)) * (6/(6*a-2)) + (1/a + 1/(1-b))) * |r-q| := by
  have hab := hq.1.trans hq.2
  have ha' : a ∈ Ioo (1/3:ℝ) 1 := ⟨ha,hab.trans_lt hb⟩
  have hb' : b ∈ Ioo (1/3:ℝ) 1 := ⟨ha.trans_le hab,hb⟩
  have hp := h.interior _ ha'
  have hj := h.interior _ hb'
  have hmem : ∀ x ∈ Icc a b, x ∈ Ioo (1/3:ℝ) 1 :=
    fun _ hx => ⟨ha.trans_le hx.1,hx.2.trans_lt hb⟩
  have hm : ∀ x ∈ Icc a b, p x ∈ Icc (p a) (p b) := by
    intro x hx
    have hx' := h.optimum (hmem _ hx)
    constructor
    · rcases hx.1.eq_or_lt with he|hl
      · exact le_of_eq (congrArg p he)
      · exact (h.optimum ha').ordered hx' hl
    · rcases hx.2.eq_or_lt with he|hl
      · exact le_of_eq (congrArg p he)
      · exact hx'.ordered (h.optimum hb') hl
  have hw := h.shift_bound ha (q := q) (r := r)
    ⟨hq.1,hq.2.trans_lt hb⟩ ⟨hr.1,hr.2.trans_lt hb⟩
  have h0 := hp.1
  have h1 := sub_pos.mpr hj.2
  have hV := (V_interval hp.1 hj.2 (hm _ hq) (hm _ hr)).trans
    (mul_le_mul_of_nonneg_left hw (by positivity))
  have hQ := V_interval (by linarith : 0 < a) hb hq hr
  rw [(h.deriv_V (hmem _ hr)).deriv,(h.deriv_V (hmem _ hq)).deriv,
      show 6*(V (p r)-V r)-6*(V (p q)-V q)=
        6*((V (p r)-V (p q))-(V r - V q)) by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 6)]
  have hw' := (abs_sub _ _).trans (add_le_add hV hQ)
  exact (mul_le_mul_of_nonneg_left hw' (by norm_num : (0:ℝ) ≤ 6)).trans_eq (by ring)
end Edge

