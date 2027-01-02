import EdgeBulk
import EdgeRecovery

open Real Filter Topology Set
noncomputable section
namespace EdgeWindow

/-- Uniform physical inputs on a fixed subcritical interval. The index of a
    row ranges over all naturals by constant extension past 6n. The symbol a
    denotes the squared edge and M n p the magnetization at the real field
    sqrt (a p + 2/n). There is no assumption involving any displaced sequence. -/
structure Ray (lo pc A B c : ℝ) (N : ℕ) (b : ℕ → ℕ → ℝ)
    (a Q : ℝ → ℝ) (M : ℕ → ℝ → ℝ) : Prop where
  left : 0 ≤ lo
  interval : lo < pc
  unit : pc ≤ 1
  cnst : Constants A B
  exponent : 0 < c
  closes : Tendsto Q (𝓝[<] pc) (𝓝 0)
  angles : ∀ q ∈ Ioo lo pc, 0 < a q ∧ a q ≤ 1 ∧ a q ≤ Q q ∧ Q q-a q ≤ 2*(a q)^2
  speed : ∀ p ∈ Ioo lo pc, ∀ q ∈ Ioo lo pc, p < q →
    Q q ≤ Q p ∧ Q p-Q q ≤ A*(q-p)*(Q p)^((8:ℝ)/15)
  row : ∀ n ≥ N, (∀ k, 0 ≤ b n k) ∧ Monotone (b n) ∧ ∀ k, b n k ≤ 1
  bulk : ∀ n ≥ N, ∀ p ∈ Ioo lo pc, Bulk n (EdgeTilt.H n (b n) p) (M n p) (Q p) A
  field : ∀ n ≥ N, ∀ q ∈ Ioo lo pc,
    -B*log (2*(n:ℝ)) ≤ log (M n q) ∧ log (M n q) ≤ 0 ∧
    log (M n q) ≤ B*L n (a q) - c*log n ∧ |log (M n q) - log (M (2*n) q)| ≤ 1
  comparison : ∀ n ≥ N, ∀ p ∈ Ioo lo pc, ∀ q ∈ Ioo lo pc, p < q →
    log (M n q) - log (M n p) ≤ A*(q-p)*(a q + 2/n)^((-1:ℝ)/3)

/-- The angle hypotheses follow from the physical change of variables. -/
lemma angle_data {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1/2) :
    0 < θ^2 ∧ θ^2 ≤ 1 ∧ θ^2 ≤ -log (cos θ ^ 2) ∧
      -log (cos θ ^ 2)-θ^2 ≤ 2*(θ^2)^2 := by
  refine ⟨by positivity,by nlinarith,EdgeKernel.angle_lower ht.le hu,?_⟩
  have t := (abs_le.mp (Edge.angle_gap ht hu)).2
  rw [show 1 - sin θ ^ 2 = cos θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]] at t
  linarith

variable {lo pc A B c : ℝ} {N : ℕ} {b : ℕ → ℕ → ℝ}
  {a Q : ℝ → ℝ} {M : ℕ → ℝ → ℝ} {q : ℕ → ℝ}
  {r i j : ℕ → ℕ}

lemma Ray.mem (h : Ray lo pc A B c N b a Q M)
    (hq : Tendsto q atTop (𝓝[<] pc)) : ∀ᶠ n in atTop, q n ∈ Ioo lo pc :=
  hq.eventually (Ioo_mem_nhdsLT h.interval)

lemma Ray.closing (h : Ray lo pc A B c N b a Q M)
    (hq : Tendsto q atTop (𝓝[<] pc)) :
    Tendsto (fun n => a (q n)) atTop (𝓝 0) := by
  exact squeeze_zero' ((h.mem hq).mono fun _ u => (h.angles _ u).1.le)
    ((h.mem hq).mono fun _ u => (h.angles _ u).2.2.1) (h.closes.comp hq)

theorem Ray.windows (h : Ray lo pc A B c N b a Q M)
    (hq : Tendsto q atTop (𝓝[<] pc)) (hr : Tendsto r atTop atTop)
    (hj : ∀ᶠ n in atTop, (i n : ℝ) = 6*(r n:ℝ)*q n) :
    ∀ᶠ n in atTop, ∃ p, Window (r n) (i n) (b (r n)) (q n) p (a (q n))
      (Q (q n)) (Q p) (M (r n) (q n)) (M (r n) p) A B := by
  have hr' : Tendsto (fun n => (r n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hr
  have ha := h.closing hq
  have hp := (h.mem hq).mono fun _ u => (h.angles _ u).1
  have hb : 0 < B := by linarith [h.cnst.one]
  let d := fun n => shift (r n) (a (q n)) B
  let p := fun n => q n - d n
  have hd : Tendsto d atTop (𝓝 0) := EdgeLimits.shift_tendsto hr' ha hp B
  have hp' : Tendsto p atTop (𝓝 pc) := by
    simpa [p] using (hq.mono_right nhdsWithin_le_nhds).sub hd
  have pm : ∀ᶠ n in atTop, p n < q n := by
    filter_upwards [hp,hr'.eventually (eventually_gt_atTop 0)] with n hn hu
    exact sub_lt_self _ (shift_pos hu hn.le hb)
  have pl : Tendsto p atTop (𝓝[<] pc) :=
    tendsto_nhdsWithin_iff.mpr ⟨hp',by
      filter_upwards [pm,h.mem hq] with n hn hqn
      exact hn.trans hqn.2⟩
  have sm := (((h.closes.comp pl).rpow_const
    (Or.inr (by norm_num : (0:ℝ) ≤ 1/15))).const_mul (2*A^2))
  rw [Real.zero_rpow (by norm_num : (1:ℝ)/15 ≠ 0),mul_zero] at sm
  have mg := (EdgeLimits.shift_magnetization hr' ha hp hb).const_mul A
  rw [mul_zero] at mg
  filter_upwards [h.mem hq,h.mem pl,hr.eventually (eventually_ge_atTop N),
    hr'.eventually (eventually_ge_atTop 1),hj,pm,sm.eventually_le_const zero_lt_one,
    mg.eventually_le_const zero_lt_one] with n u v nr nr1 hi lt small cost
  have eq : q n-p n = d n := sub_sub_cancel _ _
  have s := h.speed _ v _ u lt
  have m := h.comparison _ nr _ v _ u lt
  rw [eq,mul_assoc] at m
  obtain ⟨pos,cap,angle,gap⟩ := h.angles _ u
  obtain ⟨pr,mo,bd⟩ := h.row _ nr
  exact ⟨p n,nr1,pos,cap,h.left.trans_lt v.1,u.2.trans_le h.unit,hi,pr,mo,bd _,
    h.bulk _ nr _ u,h.bulk _ nr _ v,h.cnst,eq,angle,gap,s.1,small,s.2,m.trans cost⟩

theorem Ray.pair (h : Ray lo pc A B c N b a Q M)
    (hq : Tendsto q atTop (𝓝[<] pc))
    (hj : ∀ᶠ n : ℕ in atTop, (j n:ℝ) = 6*(n:ℝ)*q n) :
    ∀ᶠ n in atTop, Nonempty (Pair n (j n) (b n) (b (2*n)) (a (q n)) B c) := by
  have h2 : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => show n ≤ 2*n by omega) tendsto_id
  have hd : ∀ᶠ n : ℕ in atTop, ((2*j n : ℕ):ℝ) = 6*((2*n:ℕ):ℝ)*q n := by
    filter_upwards [hj] with n u
    push_cast
    rw [u]; ring
  filter_upwards [h.windows hq tendsto_id hj,h.windows (i := fun n => 2*j n) hq h2 hd,
    h.mem hq,eventually_ge_atTop N] with n u v z w
  obtain ⟨p,f⟩ := u
  obtain ⟨s,g⟩ := v
  obtain ⟨low,cap,field,ghs⟩ := h.field _ w _ z
  exact ⟨⟨q n,p,s,Q (q n),Q p,Q s,M n (q n),M n p,M (2*n) (q n),M (2*n) s,
    A,f,g,low,cap,field,ghs⟩⟩

/-- Both finite-order estimates and both limit statements on every sequence
    of physical ranks approaching the critical point from below. -/
theorem Ray.theorem_one (h : Ray lo pc A B c N b a Q M)
    (hq : Tendsto q atTop (𝓝[<] pc))
    (hj : ∀ᶠ n : ℕ in atTop, (j n:ℝ) = 6*(n:ℝ)*q n) :
    (∀ᶠ n : ℕ in atTop, Estimates n (b n (j n)) (b (2*n) (2*j n)) (a (q n)) B c) ∧
    (Tendsto (fun n : ℕ => √(raw n (b n (j n))) / √(a (q n))) atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ => (n:ℝ)*a (q n)/log n) atTop atTop) ∧
    (Tendsto (fun n : ℕ => (n:ℝ)*a (q n)) atTop atTop →
      Tendsto (fun n : ℕ => two n (b n (j n)) (b (2*n) (2*j n)) / a (q n))
        atTop (𝓝 1)) := by
  have e := h.pair hq hj
  exact ⟨e.mono (fun _ x => x.elim Pair.bound),
    recovery h.exponent (by linarith [h.cnst.one]) (h.closing hq) e⟩
end EdgeWindow
