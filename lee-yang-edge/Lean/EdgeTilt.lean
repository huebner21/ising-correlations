import EdgeGeometry

/-! The finite change of binomial parameter, including a uniform mean-tail
    lower bound without the central limit theorem. -/

open Real Set
noncomputable section
namespace EdgeTilt

def wt (r : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  p^k * (1-p)^(r-k) * (r.choose k : ℝ)

def H (n : ℕ) (b : ℕ → ℝ) (p : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (6*n+1), wt (6*n) p k * b k

def tail (n j : ℕ) (q : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (6*n+1), if j ≤ k then wt (6*n) q k else 0

lemma total (r : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (r+1), wt r p k = 1 := by
  unfold wt
  rw [← add_pow]
  simp

lemma wt_pos {r k : ℕ} {p : ℝ} (hk : k ≤ r) (hp : 0 < p) (hp1 : p < 1) :
    0 < wt r p k := by
  have hc := Nat.choose_pos hk
  have ha := sub_pos.mpr hp1
  unfold wt
  positivity

lemma entropy {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1) :
    2*(q-p)^2 ≤ Edge.D q p := by
  let f (z : ℝ) := q * (log q - log z) +
    (1-q)*(log (1-q) - log (1-z)) - 2*(q-z)^2
  have hd : ∀ z ∈ Icc p q, HasDerivAt f ((z-q)*(1/(z*(1-z))-4)) z := by
    intro z hz
    have hz0 := hp.trans_le hz.1
    have hz1 := sub_pos.mpr (hz.2.trans_lt hq)
    have l := (Real.hasDerivAt_log hz0.ne').const_sub (log q)
    have u := (((hasDerivAt_id' z).const_sub 1).log hz1.ne').const_sub (log (1-q))
    have v := ((hasDerivAt_id' z).const_sub q).pow 2
    convert ((l.const_mul q).add (u.const_mul (1-q))).sub (v.const_mul 2) using 1
    norm_num
    field_simp
    ring
  have hanti : AntitoneOn f (Icc p q) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc p q)
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt)
    intro z h
    have hz : z ∈ Icc p q := interior_subset h
    refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz.2) (sub_nonneg.mpr ?_)
    apply (le_div_iff₀ (mul_pos (hp.trans_le hz.1) (sub_pos.mpr (hz.2.trans_lt hq)))).mpr
    nlinarith [sq_nonneg (1-2*z)]
  have hh := hanti (left_mem_Icc.mpr hpq.le) (right_mem_Icc.mpr hpq.le) hpq.le
  unfold f at hh
  rw [Edge.D, Real.log_div (hp.trans hpq).ne' hp.ne',
    Real.log_div (sub_pos.mpr hq).ne' (sub_pos.mpr (hpq.trans hq)).ne']
  linarith

lemma weight_log {r k : ℕ} {p : ℝ} (hk : k ≤ r) (hp : 0 < p) (hp1 : p < 1) :
    log (wt r p k) = k * Edge.V p - r * Edge.X p + log (r.choose k : ℝ) := by
  have ha := sub_pos.mpr hp1
  have hc := Nat.choose_pos hk
  rw [wt, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, Nat.cast_sub hk,
    Edge.V, Edge.X]
  ring

lemma likelihood {n k j : ℕ} {p q : ℝ} (hp : 0 < p) (hpq : p < q) (hq : q < 1)
    (hj : (j:ℝ) = 6*(n:ℝ)*q) (hjk : j ≤ k) (hk : k ≤ 6*n) :
    wt (6*n) p k ≤ exp (-6*(n:ℝ)*Edge.D q p) * wt (6*n) q k := by
  have pI : p ∈ Ioo (0:ℝ) 1 := ⟨hp,hpq.trans hq⟩
  have qI : q ∈ Ioo (0:ℝ) 1 := ⟨hp.trans hpq,hq⟩
  have hwq := wt_pos hk qI.1 hq
  have ht := Edge.V_strict pI qI hpq
  have hkj : (j:ℝ) ≤ k := by exact_mod_cast hjk
  rw [← Real.log_le_log_iff (wt_pos hk hp pI.2) (mul_pos (exp_pos _) hwq),
    log_mul (exp_pos _).ne' hwq.ne', log_exp, weight_log hk hp pI.2, weight_log hk qI.1 hq,
    Edge.D_X qI pI, Nat.cast_mul, Nat.cast_ofNat]
  rw [hj] at hkj
  linarith [mul_nonneg (sub_nonneg.mpr hkj) (sub_nonneg.mpr ht.le)]

/-- Equation (20). The discarded tail is compared to the same weighted
    average at q, so no small magnetic factor is lost. -/
theorem tilted {n j : ℕ} {p q : ℝ} {b : ℕ → ℝ}
    (hp : 0 < p) (hpq : p < q) (hq : q < 1) (hj : (j:ℝ) = 6*(n:ℝ)*q)
    (hb : ∀ k, 0 ≤ b k) (hm : Monotone b) :
    H n b p ≤ b j + exp (-6*(n:ℝ)*Edge.D q p)*H n b q := by
  have hbj : b j = ∑ k ∈ Finset.range (6*n+1), wt (6*n) p k * b j := by
    rw [← Finset.sum_mul, total, one_mul]
  unfold H
  rw [hbj, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k hk'
  have hk := Nat.le_of_lt_succ (Finset.mem_range.mp hk')
  have hwp := (wt_pos hk hp (hpq.trans hq)).le
  have hwq := (wt_pos hk (hp.trans hpq) hq).le
  rcases le_total k j with h|h
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hm h) hwp)
      (mul_nonneg (exp_pos _).le (mul_nonneg hwq (hb k)))
  · apply le_add_of_nonneg_of_le (mul_nonneg hwp (hb j))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (likelihood hp hpq hq hj h hk) (hb k)

theorem tail_product {n j : ℕ} {q : ℝ} {b : ℕ → ℝ}
    (hq0 : 0 < q) (hq : q < 1) (hb : ∀ k, 0 ≤ b k) (hm : Monotone b) :
    tail n j q * b j ≤ H n b q := by
  unfold tail H
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk'
  have hw := (wt_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hk')) hq0 hq).le
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left (hm h) hw
  · rw [zero_mul]
    exact mul_nonneg hw (hb k)

theorem sandwich_of_tail {n j : ℕ} {p q : ℝ} {b : ℕ → ℝ}
    (hp : 0 < p) (hpq : p < q) (hq : q < 1) (hj : (j:ℝ) = 6*(n:ℝ)*q)
    (hb : ∀ k, 0 ≤ b k) (hm : Monotone b)
    (hpos : 0 < H n b p) (hqpos : 0 < H n b q)
    (hr : Real.log (H n b q / H n b p) ≤ 6*(n:ℝ)*(q-p)^2 - Real.log 2)
    (htail : 1 / 32 ≤ tail n j q) :
    H n b p / 2 ≤ b j ∧ b j ≤ 32 * H n b q := by
  constructor
  · have hh : exp (-6*(n:ℝ)*Edge.D q p)*H n b q ≤ H n b p / 2 := by
      rw [← Real.log_le_log_iff (mul_pos (exp_pos _) hqpos) (by positivity),
        log_mul (exp_pos _).ne' hqpos.ne', log_exp, log_div hpos.ne' (by norm_num)]
      rw [log_div hqpos.ne' hpos.ne'] at hr
      have hh := mul_le_mul_of_nonneg_left (entropy hp hpq hq) (Nat.cast_nonneg (α:=ℝ) n)
      linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (q-p))]
    linarith [tilted hp hpq hq hj hb hm]
  · have ht := tail_product (n:=n) (j:=j) (hp.trans hpq) hq hb hm
    linarith [mul_le_mul_of_nonneg_right htail (hb j)]
/- Binomial moments by discrete summation by parts. -/

def variance (r : ℕ) (q : ℝ) : ℝ := r*q*(1-q)
def avg (r : ℕ) (q : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (r+1), wt r q k * f ((k:ℝ) - r*q)

lemma next_weight {r k : ℕ} (hk : k ≤ r) (q : ℝ) :
    wt r q (k+1)*(1-q)*((k:ℝ)+1) = wt r q k * q * ((r:ℝ)-k) := by
  rcases hk.eq_or_lt with h|h
  · subst k
    simp [wt]
  have hc : (r.choose (k+1) : ℝ) * ((k:ℝ)+1) = (r.choose k : ℝ)*((r:ℝ)-k) := by
    rw [← Nat.cast_sub hk]
    exact_mod_cast Nat.choose_succ_right_eq r k
  unfold wt
  rw [show r-k = r-(k+1)+1 by omega, pow_succ (1-q), pow_succ q]
  linear_combination q^k * q * (1-q)^(r-(k+1)) * (1-q) * hc

lemma stein (r : ℕ) (q : ℝ) (f : ℝ → ℝ) :
    avg r q (fun y => y * f y - (variance r q - q*y) * (f (y+1)-f y)) = 0 := by
  let T (k : ℕ) := wt r q k * (1-q) * (k:ℝ) * f ((k:ℝ)-r*q)
  unfold avg
  calc
    _ = ∑ k ∈ Finset.range (r+1), (T k - T (k+1)) := by
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      dsimp only [T]
      rw [Nat.cast_add, Nat.cast_one, next_weight hk', show (k:ℝ)+1-r*q=k-r*q+1 by ring]
      unfold variance
      ring
    _ = - ∑ k ∈ Finset.range (r+1), (T (k+1)-T k) := by
      rw [← Finset.sum_neg_distrib]
      simp only [neg_sub]
    _ = 0 := by
      rw [Finset.sum_range_sub]
      simp [T,wt]

lemma avg_const (r : ℕ) (q c : ℝ) : avg r q (fun _ => c) = c := by
  unfold avg
  rw [← Finset.sum_mul, total, one_mul]

lemma avg_add (r : ℕ) (q : ℝ) (f g : ℝ → ℝ) :
    avg r q (fun y => f y + g y) = avg r q f + avg r q g := by
  simp only [avg,mul_add,Finset.sum_add_distrib]

lemma avg_sub (r : ℕ) (q : ℝ) (f g : ℝ → ℝ) :
    avg r q (fun y => f y - g y) = avg r q f - avg r q g := by
  simp only [avg,mul_sub,Finset.sum_sub_distrib]

lemma avg_scale (r : ℕ) (q a : ℝ) (f : ℝ → ℝ) :
    avg r q (fun y => a * f y) = a * avg r q f := by
  unfold avg
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intros
  ring

lemma binomial_moments (r : ℕ) (q : ℝ) :
    avg r q (fun y => y) = 0 ∧
    avg r q (fun y => y^2) = variance r q ∧
    avg r q (fun y => y^4) =
      3 * variance r q ^2 + (1 - 6*q*(1-q)) * variance r q := by
  let v := variance r q
  have h1 := stein r q (fun _ => 1)
  simp only [mul_one,sub_self,mul_zero,sub_zero] at h1
  have h2 : avg r q (fun y => y^2 + q*y - v) = 0 := by
    refine Eq.trans ?_ (stein r q (fun y => y))
    congr 1
    funext y
    dsimp only [v]
    ring
  rw [avg_sub, avg_add, avg_scale, avg_const, h1, mul_zero, add_zero, sub_eq_zero] at h2
  have h3 : avg r q (fun y => y^3 + (2*q)*y^2 + (q-2*v)*y - v) = 0 := by
    refine Eq.trans ?_ (stein r q (fun y => y^2))
    congr 1
    funext y
    dsimp only [v]
    ring
  rw [avg_sub, avg_add, avg_add, avg_scale, avg_scale, avg_const, h1, h2] at h3
  have h4 : avg r q (fun y =>
      y^4 + (3*q)*y^3 + (3*q-3*v)*y^2 + (q-3*v)*y - v) = 0 := by
    refine Eq.trans ?_ (stein r q (fun y => y^3))
    congr 1
    funext y
    dsimp only [v]
    ring
  rw [avg_sub, avg_add, avg_add, avg_add, avg_scale, avg_scale, avg_scale, avg_const,
    h1, h2] at h4
  refine ⟨h1,h2,?_⟩
  change _ = 3*v^2 + (1-6*q*(1-q))*v
  linear_combination h4 - 3*q*h3
lemma variance_lower {r j : ℕ} {q : ℝ} (hr : 0 < r)
    (hq : 0 < q) (hq1 : q < 1) (hj : (j:ℝ) = r*q) :
    1/2 ≤ variance r q := by
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hm : (1:ℝ) ≤ j := by
    have hj0 : 0 < (j:ℝ) := by rw [hj]; positivity
    have hh : 0 < j := by exact_mod_cast hj0
    exact_mod_cast Nat.succ_le_of_lt hh
  have hk : (j:ℝ) + 1 ≤ r := by
    have hj1 : (j:ℝ) < r := by rw [hj]; nlinarith
    have hh : j < r := by exact_mod_cast hj1
    exact_mod_cast Nat.succ_le_of_lt hh
  rw [hj] at hm hk
  unfold variance
  nlinarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hq1.le),
    mul_le_mul_of_nonneg_right hk hq.le]

/-- A quartic polynomial minorant of a half-line indicator. -/
lemma polynomial_bound {s y : ℝ} (hs : 0 ≤ s) :
    2*s^3*y + 3*s^2*y^2 - y^4 ≤ (if 0 ≤ y then 5*s^4 else 0) := by
  split_ifs with h
  · linarith [sq_nonneg (y^2 - 2*s^2),mul_nonneg (sq_nonneg s) (sq_nonneg (s-y))]
  · have hy : y ≤ 0 := (not_le.mp h).le
    have ht := mul_nonpos_of_nonpos_of_nonneg hy
      (mul_nonneg (show 0 ≤ 2*s-y by linarith) (sq_nonneg (s+y)))
    linarith

/-- At the integer mean, at least 1/32 of the mass is at or above the mean.
    This elementary bound suffices in place of applying an asymptotic CLT. -/
theorem tail_lower {n j : ℕ} {q : ℝ} (hn : 0 < n) (hq : 0 < q) (hq1 : q < 1)
    (hj : (j:ℝ) = 6*(n:ℝ)*q) : 1/32 ≤ tail n j q := by
  let r := 6*n
  let v := variance r q
  let s := 2*√v
  have hm : (j:ℝ) = (r:ℝ)*q := by simp only [r, Nat.cast_mul, Nat.cast_ofNat, hj]
  have hv : 1/2 ≤ v := variance_lower (r:=r) (by unfold r; positivity) hq hq1 hm
  have hv0 : 0 < v := by linarith
  have hs : 0 ≤ s := by unfold s; positivity
  have hs2 : s^2 = 4*v := by
    unfold s
    rw [mul_pow,Real.sq_sqrt hv0.le]
    ring
  have hs4 : s^4 = 16*v^2 := by rw [show (4:ℕ) = 2*2 by rfl, pow_mul, hs2]; ring
  have hu : avg r q (fun y => 2*s^3*y + 3*s^2*y^2 - y^4) ≤
      5*s^4 * tail n j q := by
    unfold avg tail
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k hk'
    have hw := (wt_pos (Nat.le_of_lt_succ (Finset.mem_range.mp hk')) hq hq1).le
    apply (mul_le_mul_of_nonneg_left (polynomial_bound (y:=(k:ℝ)-r*q) hs) hw).trans
    have he : 0 ≤ (k:ℝ) - r*q ↔ j ≤ k := by
      rw [← hm, sub_nonneg]
      exact Nat.cast_le
    rw [if_congr he rfl rfl]
    split <;> apply le_of_eq <;> unfold r <;> ring
  obtain ⟨h1,h2,h4⟩ := binomial_moments r q
  rw [avg_sub,avg_add,avg_scale,avg_scale,h1,h2,h4,hs2,hs4] at hu
  change 2*s^3 * 0 + 3*(4*v)*v - (3*v^2 + (1-6*q*(1-q))*v)
      ≤ 5*(16*v^2)*tail n j q at hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv0)
  have he := mul_nonneg (mul_nonneg hq.le (sub_nonneg.mpr hq1.le)) hv0.le
  nlinarith [mul_le_mul_of_nonneg_right hv hv0.le, sq_nonneg v]

theorem sandwich {n j : ℕ} {p q : ℝ} {b : ℕ → ℝ}
    (hp : 0 < p) (hpq : p < q) (hq : q < 1) (hj : (j:ℝ) = 6*(n:ℝ)*q)
    (hb : ∀ k, 0 ≤ b k) (hm : Monotone b)
    (hpos : 0 < H n b p) (hqpos : 0 < H n b q)
    (hr : Real.log (H n b q / H n b p) ≤ 6*(n:ℝ)*(q-p)^2 - Real.log 2) :
    H n b p / 2 ≤ b j ∧ b j ≤ 32 * H n b q := by
  refine sandwich_of_tail hp hpq hq hj hb hm hpos hqpos hr ?_
  rcases Nat.eq_zero_or_pos n with h|h
  · subst n
    simp at hj
    subst j
    norm_num [tail, wt]
  · exact tail_lower h (hp.trans hpq) hq hj

end EdgeTilt
