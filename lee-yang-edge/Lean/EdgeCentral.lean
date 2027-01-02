import EdgeWindow
import EdgeTilt

open Real Set Filter Topology
noncomputable section
namespace EdgeWindow

/-- B can be fixed uniformly before the two limits. -/
structure Constants (A B : ℝ) : Prop where
  A1 : 1 ≤ A
  big : 144*A^2 ≤ B
  grow : A*log (3+2*B) ≤ (B-A)*log 2

lemma Constants.le {A B : ℝ} (h : Constants A B) : A ≤ B := by
  nlinarith [h.big,h.A1]

lemma Constants.one {A B : ℝ} (h : Constants A B) : 1 ≤ B := h.A1.trans h.le

lemma choose_B {A : ℝ} (hA : 1 ≤ A) : Constants A ((32*A)^2) := by
  have a0 : 0 < A := by linarith
  constructor
  · exact hA
  · nlinarith
  · have hb : A ≤ (32*A)^2 := by nlinarith
    have t := log_le_log (show 0 < 3+2*(32*A)^2 by positivity)
      (show 3+2*(32*A)^2 ≤ (64*A)^2 by nlinarith)
    rw [log_pow] at t
    norm_num at t
    have u := log_le_sub_one_of_pos (show 0 < 64*A by positivity)
    have v : log (3+2*(32*A)^2) ≤ 128*A := by linarith
    nlinarith [mul_le_mul_of_nonneg_left v a0.le,
      mul_le_mul_of_nonneg_left half_log_two (sub_nonneg.mpr hb)]

/-- Equivalent short proof of (21). Use the largest gap on the small interval
    in the speed bound. When P > 2Q the small factor is P^(1/15). -/
theorem oscillation_of_speed {r a A B d Q P : ℝ} (hr : 0 < r)
    (ha : 0 < a) (hc : Constants A B) (hd : d = shift r a B)
    (hQ : 0 ≤ Q) (hQa : Q ≤ 3*a) (hP : Q ≤ P)
    (hs : 2*A^2*P^((1:ℝ)/15) ≤ 1)
    (hv : P-Q ≤ A*d*P^((8:ℝ)/15)) : P-Q ≤ d^2 := by
  have b0 : 0 < B := by linarith [hc.one]
  have a0 : 0 < A := by linarith [hc.A1]
  have d0 : 0 < d := hd.symm ▸ shift_pos hr ha.le b0
  have h0 := hQ.trans hP
  have hd2 : r*d^2 = B*W r a := by rw [hd, shift_sq hr ha.le b0]
  have pw : (P ^ ((8:ℝ)/15))^2 = P * P^((1:ℝ)/15) := by
    rw [← Real.rpow_mul_natCast h0]
    by_cases hz : P = 0
    · rw [hz,zero_mul, Real.zero_rpow (by norm_num)]
    · rw [show (8:ℝ)/15 * (↑(2:ℕ):ℝ) = 1+1/15 by norm_num,
        Real.rpow_add (lt_of_le_of_ne h0 (Ne.symm hz)), Real.rpow_one]
  rcases le_total P (2*Q) with sml|large
  · have he : P^((8:ℝ)/15) ≤ 6*a^((8:ℝ)/15) := by
      calc
        _ ≤ (6*a)^((8:ℝ)/15) := Real.rpow_le_rpow h0 (by linarith) (by norm_num)
        _ ≤ _ := by
          rw [Real.mul_rpow (by norm_num) ha.le]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
    have h1 : (6*A*a^((8:ℝ)/15))^2 ≤ d^2 := by
      apply le_of_mul_le_mul_left _ hr
      calc
        _ = 36*A^2 * (r*(a^((8:ℝ)/15))^2) := by ring
        _ ≤ B * W r a := mul_le_mul (by nlinarith [hc.big]) (W_magnitude hr.le ha)
          (by positivity) b0.le
        _ = _ := hd2.symm
    have h2 : 6*A*a^((8:ℝ)/15) ≤ d := by nlinarith
    linarith [mul_le_mul_of_nonneg_left he (mul_pos a0 d0).le,
      mul_le_mul_of_nonneg_left h2 d0.le]
  · have sq := pow_le_pow_left₀ (sub_nonneg.mpr hP) hv 2
    rw [mul_pow, pw] at sq
    have ee : (P-Q)^2 ≤ d^2*(P-Q) := by
      linarith [mul_le_mul_of_nonneg_right hs (mul_nonneg h0 (sq_nonneg d)),
        mul_le_mul_of_nonneg_right large (sq_nonneg d)]
    nlinarith

/-- The measured exponential cost of a binomial average at one coupling.
    No individual rank appears here. -/
structure Bulk (r H M Q A : ℝ) : Prop where
  hpos : 0 < H
  mpos : 0 < M
  lo : log M - r*Q - A*L r Q ≤ log H
  hi : log H ≤ log M - r*Q + A*L r Q

/-- Physical data for the comparison at q and the displaced coupling p.
    The input speed estimate is the integrated one-sided speed on [p,q].
    The only assumption linking magnetizations is the real-field comparison. -/
structure Window (n j : ℕ) (b : ℕ → ℝ) (q p a Q P M T A B : ℝ) : Prop where
  hn : 1 ≤ (n:ℝ)
  ha : 0 < a
  ha1 : a ≤ 1
  hp : 0 < p
  hq : q < 1
  hj : (j:ℝ) = 6*(n:ℝ)*q
  hb : ∀ k, 0 ≤ b k
  mono : Monotone b
  cap : b j ≤ 1
  base : Bulk n (EdgeTilt.H n b q) M Q A
  moved : Bulk n (EdgeTilt.H n b p) T P A
  constants : Constants A B
  diff : q-p = shift n a B
  angle : a ≤ Q
  angular : Q-a ≤ 2*a^2
  anti : Q ≤ P
  small : 2*A^2*P^((1:ℝ)/15) ≤ 1
  speed : P-Q ≤ A*(q-p)*P^((8:ℝ)/15)
  mag : log M - log T ≤ 1

/-- A rank bound with the magnetization kept. The second inequality,
    from the unshifted row alone, retains the sign needed for necessity. -/
structure Entry (r b M a B : ℝ) : Prop where
  pos : 0 < b
  cap : b ≤ 1
  mpos : 0 < M
  close : |-log b + log M - r*a| ≤ 8*B*W r a
  oneway : log b + r*a ≤ log M + 6*B*L r a

theorem central {n j : ℕ} {b : ℕ → ℝ} {q p a Q P M T A B : ℝ}
    (h : Window n j b q p a Q P M T A B)
    : Entry n (b j) M a B := by
  obtain ⟨hn,ha,ha1,hp,hq,hj,hb,hm,hcap,u,v,hc,hd,hQ,hQa,hP,hs,hv,hM⟩ := h
  have r : 0 < (n:ℝ) := by linarith
  have a0 := ha.le
  have A0 : 0 ≤ A := by linarith [hc.A1]
  have B0 : 0 < B := by linarith [hc.one]
  have q0 := ha.trans_le hQ
  have p0 := q0.trans_le hP
  have q3 : Q ≤ 3*a := by nlinarith
  have dp : p < q := sub_pos.mp (hd.symm ▸ shift_pos r a0 B0)
  have osc := oscillation_of_speed r ha hc hd q0.le q3 hP hs hv
  have cost : (n:ℝ)*(q-p)^2 = B*W n a := by rw [hd,shift_sq r a0 B0]
  have err1 : A*L n Q ≤ B*L n a :=
    scale_log r.le ha ha1 q0.le A0 hc.le hc.grow
      (by linarith [mul_le_mul_of_nonneg_left q3 r.le, mul_nonneg B0.le (W_pos r.le a0).le])
  have err2 : A*L n P ≤ B*L n a :=
    scale_log r.le ha ha1 p0.le A0 hc.le hc.grow
      (by linarith [mul_le_mul_of_nonneg_left osc r.le, mul_le_mul_of_nonneg_left q3 r.le])
  have w := mul_le_mul_of_nonneg_left (L_le_W r.le a0) B0.le
  have l : log 2 ≤ B*L n a :=
    (L_ge r.le a0).trans (le_mul_of_one_le_left (L_pos r.le a0).le hc.one)
  have rat : log (EdgeTilt.H n b q / EdgeTilt.H n b p) ≤ 6*(n:ℝ)*(q-p)^2 - log 2 := by
    rw [Real.log_div u.hpos.ne' v.hpos.ne']
    linarith [u.hi,v.lo,half_log_two,mul_le_mul_of_nonneg_left osc r.le]
  obtain ⟨low,high⟩ :=
    EdgeTilt.sandwich hp dp hq hj hb hm v.hpos u.hpos rat
  have bj := lt_of_lt_of_le (by have := v.hpos; positivity) low
  have lowlog := log_le_log (by have := v.hpos; positivity) low
  have highlog := log_le_log bj high
  rw [Real.log_div v.hpos.ne' (by norm_num)] at lowlog
  rw [Real.log_mul (by norm_num) u.hpos.ne'] at highlog
  have five : log 32 = 5 * log 2 := by
    rw [show (32:ℝ) = 2^5 by norm_num,Real.log_pow]; norm_num
  have aa : a^2 ≤ a*a^((1:ℝ)/15) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge ha ha1 (show (1:ℝ)/15 ≤ 1 by norm_num)) a0
  have aq : (n:ℝ)*(Q-a) ≤ 2*B*W n a := by
    have hw : (n:ℝ)*(a*a^((1:ℝ)/15)) ≤ W n a :=
      le_add_of_nonneg_right (L_pos r.le a0).le
    linarith [mul_le_mul_of_nonneg_left hQa r.le, mul_le_mul_of_nonneg_left aa r.le,
      le_mul_of_one_le_left (W_pos r.le a0).le hc.one]
  refine ⟨bj,hcap,u.mpos,abs_le.mpr ⟨?_,?_⟩,?_⟩
  · linarith [u.hi,mul_le_mul_of_nonneg_left hQ r.le,half_log_two]
  · linarith [v.lo,mul_le_mul_of_nonneg_left osc r.le,half_log_two]
  · linarith [u.hi,mul_le_mul_of_nonneg_left hQ r.le]
end EdgeWindow
