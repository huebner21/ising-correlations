import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Moment kernels and transfer to the moving edge

All logarithms are natural. The derivative in the transfer theorem
is in the log-odds coordinate. The coefficient identities, field input,
semiconcavity and the limiting zero measure are outside this module.
-/

open Finset Set Real

noncomputable section
namespace EdgeMoment

/-- Kernel for the convolution of the moments at order n-1 (n positive). -/
def conv (n : ℕ) (x y : ℝ) : ℝ :=
  ∑ i ∈ range n, x ^ i * y ^ (n - 1 - i)

theorem conv_swap (n : ℕ) (x y : ℝ) : conv n x y = conv n y x := by
  exact geom_sum₂_comm x y n

theorem conv_diff (n : ℕ) (x y : ℝ) :
    conv n x y - conv (n+1) x y = (1-x) * conv n x y - y^n := by
  rw [conv_swap n x y, conv_swap (n+1) x y]
  unfold conv
  rw [Nat.add_sub_cancel, geom_sum₂_succ_eq]
  ring

theorem conv_diag (n : ℕ) (x : ℝ) : conv n x x = n * x^(n-1) := by
  exact geom_sum₂_self x n

theorem conv_le {x y : ℝ} (n : ℕ) (hy : 0 ≤ y) (hxy : y ≤ x) :
    conv n x y ≤ n * x^(n-1) := by
  rw [← conv_diag]
  exact sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy _) (pow_nonneg (hy.trans hxy) _)

/-- A bound for the convolution including its diagonal values. -/
theorem weighted_conv {x y : ℝ} {n : ℕ} (_hn : 0 < n) (hy : 0 ≤ y)
    (hxy : y ≤ x) (hx : x ≤ 1) :
    conv n x y * ((1-x)+(1-y)) ≤ x^(n-1) * (1+2*n*(1-x)) := by
  have hx0 := hy.trans hxy
  have hpow : x^n ≤ x^(n-1) := by
    exact pow_le_pow_of_le_one hx0 hx (Nat.sub_le n 1)
  have heq : conv n x y * (x-y) = x^n - y^n := geom_sum₂_mul _ _ _
  have hb := mul_le_mul_of_nonneg_right (conv_le n hy hxy) (sub_nonneg.mpr hx)
  linarith only [hpow, heq, hb, pow_nonneg hy n]

def upper (n : ℕ) (x y : ℝ) : ℝ :=
  (1-x) * (x^(n-1) * (1+2*n*(1-x))) / ((1-x)+(1-y))

theorem upper_nonneg (n : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy1 : y ≤ 1) :
    0 ≤ upper n x y := by
  have h := sub_nonneg.mpr hx1
  have h' := sub_nonneg.mpr hy1
  unfold upper
  positivity

theorem ordered_kernel {x y : ℝ} {n : ℕ} (hn : 0 < n) (hy : 0 ≤ y)
    (hxy : y ≤ x) (hx : x ≤ 1) :
    conv n x y - conv (n+1) x y ≤ upper n x y := by
  rw [conv_diff]
  by_cases he : x = 1
  · subst x
    simp [upper, pow_nonneg hy n]
  have h := lt_of_le_of_ne hx he
  have h' := sub_nonneg.mpr (hxy.trans hx)
  have den := add_pos_of_pos_of_nonneg (sub_pos.mpr h) h'
  apply (sub_le_self _ (pow_nonneg hy n)).trans
  unfold upper
  rw [le_div_iff₀ den, mul_assoc]
  exact mul_le_mul_of_nonneg_left (weighted_conv hn hy hxy hx) (sub_nonneg.mpr hx)

/-- Symmetric pointwise inequality. No assumption on atoms is needed. -/
theorem pair_kernel {n : ℕ} (hn : 0 < n) {x y : ℝ}
    (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    conv n x y - conv (n+1) x y ≤ upper n x y + upper n y x := by
  rcases le_total y x with h|h
  · exact (ordered_kernel hn hy.1 h hx.2).trans
      (le_add_of_nonneg_right (upper_nonneg n hy.1 hy.2 hx.2))
  · rw [conv_swap n x y, conv_swap (n+1) x y]
    exact (ordered_kernel hn hx.1 h hy.2).trans
      (le_add_of_nonneg_left (upper_nonneg n hx.1 hx.2 hy.2))

theorem resolvent {z w : ℝ} (hz : 0 < z) (hw : 0 ≤ w) (hz1 : z ≤ 1) :
    1/(z+w) ≤ 1/(z+w-z*w) := by
  have h : 0 < z+w-z*w := by nlinarith
  exact one_div_le_one_div_of_le h (sub_le_self _ (mul_nonneg hz.le hw))


/-- Width of the comparison interval, with r = ρ/3. -/
def width (g r : ℝ) : ℝ := g ^ ((1+r)/2) * (1 - log g) ^ ((1:ℝ)/3)

def loss (r : ℝ) : ℝ := 1 + 100 * (1 + 1/r)

theorem loss_pos {r : ℝ} (hr : 0 < r) : 0 < loss r := by
  unfold loss
  positivity

theorem width_pos {g r : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) : 0 < width g r := by
  have he : 0 < 1 - log g := by linarith [log_nonpos hg.le hg1]
  unfold width
  positivity

theorem log_cost {g r : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hr : 0 < r) :
    1 - log g ≤ (1 + 1/r) * g^(-r) := by
  have h := abs_log_mul_self_rpow_lt g r hg hg1 hr
  have h1 := rpow_le_one hg.le hg1 hr.le
  rw [rpow_neg hg.le, ← div_eq_mul_inv, le_div_iff₀ (rpow_pos_of_pos hg r)]
  linarith [neg_le_abs (log g * g ^ r)]

/-- Choosing twice the unrounded order avoids a separate small-order case.
Bounds are uniform on the full range 0 < g ≤ 1. -/
theorem choose_order {g r : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ n : ℕ, 2 ≤ n ∧
      (n:ℝ) * g + log (32*n) ≤ loss r * (n*g) ∧
      (n:ℝ) * g ^ ((3 + 3*r)/2) ≤ 3 * width g r ∧
      3 * log (32*n) / n ≤ 300 * width g r ^ 2 := by
  let L : ℝ := 1 - log g
  let t : ℝ := L ^ ((1:ℝ)/3)
  let a : ℝ := g ^ (-1-r) * t
  have hl := log_nonpos hg.le hg1
  have hL : 1 ≤ L := by unfold L; linarith
  have hLp : 0 < L := by linarith
  have ht : 1 ≤ t := one_le_rpow hL (by norm_num)
  have htp : 0 < t := by linarith
  have ha : 1 ≤ a :=
    one_le_mul_of_one_le_of_one_le (one_le_rpow_of_pos_of_le_one_of_nonpos hg hg1 (by linarith)) ht
  have hap : 0 < a := by linarith
  let n : ℕ := ⌈2*a⌉₊
  have hn : 2*a ≤ n := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ 3*a := by
    have hu : (n:ℝ) < 2*a+1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hn2 : (2:ℝ) ≤ n := by linarith
  have hnp : (0:ℝ) < n := by linarith
  have hlog : log (32*n) ≤ 100 * L := by
    calc
      _ ≤ log (96*a) := log_le_log (by positivity) (by linarith)
      _ = log 96 + ((-1-r)*log g + (1/3)*log L) := by
        rw [log_mul (by norm_num) hap.ne']
        unfold a t
        rw [log_mul (by positivity) (by positivity), log_rpow hg, log_rpow hLp]
      _ ≤ _ := by
        have h1 := log_le_self (show (0:ℝ) ≤ 96 by norm_num)
        have h2 := log_le_self hLp.le
        have h3 := mul_nonneg (sub_nonneg.mpr hr1) (neg_nonneg.mpr hl)
        unfold L at *
        linarith
  refine ⟨n, by exact_mod_cast hn2, ?_, ?_, ?_⟩
  · have hng : g ^ (-r) ≤ n*g := by
      calc
        _ ≤ g ^ (-r)*t := le_mul_of_one_le_right (by positivity) ht
        _ = a*g := by
          unfold a
          rw [mul_right_comm, ← rpow_add_one hg.ne', show -1-r+1=-r by ring]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hg.le
    have hL' : L ≤ (1 + 1/r)*(n*g) :=
      (log_cost hg hg1 hr).trans (mul_le_mul_of_nonneg_left hng (by positivity))
    unfold loss
    linarith
  · apply (mul_le_mul_of_nonneg_right hn' (rpow_pos_of_pos hg ((3 + 3*r)/2)).le).trans
    unfold width a t L
    rw [mul_assoc, mul_right_comm (g ^ (-1-r)), ← rpow_add hg,
      show -1-r+(3+3*r)/2 = (1+r)/2 by ring]
  · have heq : a * width g r ^ 2 = L := by
      change g ^ (-1-r) * t * (g ^ ((1+r)/2) * t)^2 = L
      have hcan : g^(-1-r) * (g^((1+r)/2))^2 = 1 := by
        rw [← rpow_mul_natCast hg.le, ← rpow_add hg]
        norm_num
      have ht3 : t^3 = L := by
        unfold t
        rw [← rpow_mul_natCast hLp.le]
        norm_num
      calc
        _ = (g ^ (-1-r) * (g ^ ((1+r)/2))^2) * t^3 := by ring
        _ = L := by rw [hcan, one_mul, ht3]
    rw [div_le_iff₀ hnp]
    linarith only [hlog, heq, hLp, mul_le_mul_of_nonneg_right hn (sq_nonneg (width g r))]

/-- At the chosen order, the finite bound is proportional to the width. -/
theorem finite_width {g r C N T : ℝ} (hg : 0 < g) (hr : 0 < r)
    (hC : 0 ≤ C) (hN : 0 < N) (hT : 0 ≤ T)
    (h1 : T ≤ loss r * (N*g)) (h2 : N * g ^ ((3 + 3*r)/2) ≤ 3 * width g r) :
    C * N^(-((1+3*r)/2)) * T^((3+3*r)/2) ≤
      (3*C*(loss r)^((3+3*r)/2)) * width g r := by
  have hp := loss_pos hr
  have he : N^(-((1+3*r)/2)) * N^((3+3*r)/2) = N := by
    rw [← rpow_add hN, show -((1+3*r)/2)+(3+3*r)/2=1 by ring, rpow_one]
  calc
    _ ≤ C * N^(-((1+3*r)/2)) * (loss r * (N*g))^((3+3*r)/2) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow hT h1 (by positivity)) (by positivity)
    _ = C * (loss r)^((3+3*r)/2) * (N * g^((3+3*r)/2)) := by
      rw [mul_rpow hp.le (by positivity), mul_rpow hN.le hg.le]
      linear_combination C * loss r ^ ((3+3*r)/2) * g ^ ((3+3*r)/2) * he
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_left h2
        (show 0 ≤ C * loss r ^ ((3+3*r)/2) by positivity)]


/-- The measured segment may stop at the critical point. A and B denote the
true costs at a and a + width respectively. If b < a + width the additional
condition is that the cost has already reached its terminal value at b.
The slope s is the negative of a supporting derivative in log odds.
We only use one side of the finite-order cost error at each endpoint. -/
theorem transfer {g r C a b A B s : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hr : 0 < r)
    (hr1 : r ≤ 1) (hC : 0 ≤ C) (hab : a ≤ b) (hcut : b ≤ a + width g r)
    (supp : B ≤ A - s * width g r + (3/4) * width g r ^ 2)
    (approx : ∀ n : ℕ, 2 ≤ n → ∃ f f' : ℝ → ℝ,
      A ≤ f a ∧ f b ≤ B + 3 * log (32*n)/n ∧
      (∀ x ∈ Icc a b, HasDerivWithinAt f (f' x) (Icc a b) x) ∧
      (∀ x ∈ Ico a b, |f' x| ≤ C * (n:ℝ)^(-((1+3*r)/2)) *
        (n*g + log (32*n))^((3+3*r)/2))) :
    s ≤ (301 + 3*C*(loss r)^((3+3*r)/2)) * width g r := by
  obtain ⟨n, hn, h1, h2, h3⟩ := choose_order hg hg1 hr hr1
  obtain ⟨f, f', hf, hf', hder, hbound⟩ := approx n hn
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have ht := log_nonneg (show (1:ℝ) ≤ 32*n by linarith)
  have hc := finite_width hg hr hC hnp (by positivity) h1 h2
  let c := 3*C*(loss r)^((3+3*r)/2)
  have hw : 0 < width g r := width_pos hg hg1
  have hpos := loss_pos hr
  have hcw : 0 ≤ c * width g r := by unfold c; positivity
  have hh : ∀ x ∈ Ico a b, ‖f' x‖ ≤ c * width g r := by
    intro x hx
    rw [Real.norm_eq_abs]
    exact (hbound x hx).trans hc
  have d := norm_image_sub_le_of_norm_deriv_le_segment' hder hh b ⟨hab, le_rfl⟩
  rw [Real.norm_eq_abs] at d
  have du := (neg_le_abs (f b - f a)).trans (d.trans
      (mul_le_mul_of_nonneg_left (show b-a ≤ width g r by linarith) hcw))
  apply le_of_mul_le_mul_right _ hw
  change s * width g r ≤ (301 + c) * width g r * width g r
  linarith only [hf, hf', h3, du, supp, sq_nonneg (width g r)]

/-- Absorption of the logarithm with a strict margin at ρ=1/5. -/
theorem width_power {g r : ℝ} (hg : 0 < g) (hg1 : g ≤ 1) (hr : 1/15 < r) :
    width g r ≤ (1 + 1/((1+r)/2-8/15)) * g ^ ((8:ℝ)/15) := by
  have h : 0 < (1+r)/2-8/15 := by linarith
  have hl : 1 ≤ 1-log g := by linarith [log_nonpos hg.le hg1]
  have hw : (1-log g)^((1:ℝ)/3) ≤ (1-log g)^((1:ℝ)) :=
    rpow_le_rpow_of_exponent_le hl (by norm_num)
  rw [rpow_one] at hw
  unfold width
  apply (mul_le_mul_of_nonneg_left (hw.trans (log_cost hg hg1 h)) (rpow_pos_of_pos hg _).le).trans
  rw [← mul_assoc, mul_comm (g ^ ((1+r)/2)), mul_assoc, ← rpow_add hg]
  rw [show (1+r)/2 + -((1+r)/2-8/15) = 8/15 by ring]

/-- Algebra yielding the strict margin from the strict bubble gain. -/
theorem strict_power {δ : ℝ} (h : 0 < δ) (h1 : δ < 1) :
    1/5 < (2+δ)/(10-δ) ∧ (2+δ)/(10-δ) < 1 := by
  have hp : 0 < 10-δ := by linarith
  rw [lt_div_iff₀ hp, div_lt_iff₀ hp]
  constructor <;> linarith

/-- Removing the magnetization factor from the fourth-power estimate. -/
theorem field_power {h M a C : ℝ} (hh : 0 < h) (hm : 0 < M) (ha : a < 4)
    (hc : 0 < C) (h4 : M^4 ≤ C * (h*M)^a) :
    M ≤ C^((1:ℝ)/(4-a)) * h^(a/(4-a)) := by
  have hma : 0 < 4-a := by linarith
  rw [mul_rpow hh.le hm.le] at h4
  have hm4 : M ^ ((4:ℝ)-a) ≤ C * h^a := by
    rw [rpow_sub hm, div_le_iff₀ (rpow_pos_of_pos hm _), mul_assoc]
    norm_num
    exact h4
  have hu := rpow_le_rpow (by positivity) hm4 (show 0 ≤ 1/(4-a) by positivity)
  rw [← rpow_mul hm.le, mul_one_div, div_self hma.ne', rpow_one,
      mul_rpow hc.le (by positivity), ← rpow_mul hh.le, mul_one_div] at hu
  exact hu

open MeasureTheory

/-! ### A pointwise substitute for tail integration -/

theorem large_gap {n : ℕ} (hn : 2 ≤ n) {x R : ℝ} (hx : 0 ≤ x)
    (hxr : x ≤ R) (hr : R ≤ 1) (ht : 16*log (32*n) ≤ n*(R-x)) :
    x^(n-1) ≤ R^(n-1) / (32*(n:ℝ))^8 := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : ((n-1:ℕ):ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hpos : 0 < (32:ℝ) * n := by linarith
  have hR := hx.trans hxr
  have hm : x ≤ R * exp (x-R) := by
    have := mul_le_mul_of_nonneg_left (add_one_le_exp (x-R)) hR
    nlinarith
  have he : exp (x-R)^(n-1) ≤ ((32*(n:ℝ))^8)⁻¹ := by
    rw [← exp_nat_mul, ← exp_log (show 0 < (32*(n:ℝ))^8 by positivity),
      ← exp_neg, exp_le_exp, log_pow, hn1]
    norm_num
    nlinarith
  rw [div_eq_mul_inv]
  apply (pow_le_pow_left₀ hx hm (n-1)).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg hR _)

def factor (n : ℕ) (b T : ℝ) : ℝ :=
  33 * (16:ℝ)^b * (n:ℝ)^(-b) * T^(b+1)

theorem one_le_log {N : ℝ} (hn : 2 ≤ N) : 1 ≤ log (32*N) := by
  have h : 1 ≤ log (2 ^ (2:ℕ)) := by
    rw [log_pow]
    have h' := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at h'
    norm_num at *
    linarith
  exact h.trans (log_le_log (by norm_num) (by linarith))

theorem factor_small {n : ℕ} (hn : 2 ≤ n) {z b T : ℝ} (hz : 0 ≤ z)
    (hb : 0 ≤ b) (ht : 1 ≤ T) (h : n*z ≤ 16*T) :
    z^b * (1+2*n*z) ≤ factor n b T := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 0 < (n:ℝ) := by linarith
  have ht' : 0 < T := by linarith
  have hz' : z ≤ 16*T/n := by rwa [le_div_iff₀ hn', mul_comm z]
  apply (mul_le_mul (rpow_le_rpow hz hz' hb) (show 1+2*n*z ≤ 33*T by linarith)
      (by positivity) (by positivity)).trans
  unfold factor
  rw [div_rpow (by positivity) hn'.le, mul_rpow (by norm_num) ht'.le,
    rpow_neg hn'.le, rpow_add_one ht'.ne', div_eq_mul_inv]
  exact le_of_eq (by ring)

theorem factor_large {n : ℕ} (hn : 2 ≤ n) {z b T : ℝ} (hz : 0 ≤ z)
    (hz1 : z ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (ht : 1 ≤ T) :
    z^b * (1+2*n*z) ≤ factor n b T * (32*(n:ℝ))^5 := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 1 ≤ (n:ℝ) := by linarith
  have hnp : 0 < (n:ℝ) := by linarith
  have ht' : 0 < T := by linarith
  have hlo : (n:ℝ)⁻¹ ≤ factor n b T := by
    have hpow : (n:ℝ)⁻¹ ≤ (n:ℝ)^(-b) := by
      rw [← rpow_neg_one]
      exact rpow_le_rpow_of_exponent_le hn' (by linarith)
    have h16 := one_le_rpow (show (1:ℝ) ≤ 16 by norm_num) hb
    have hT := one_le_rpow ht (show 0 ≤ b+1 by positivity)
    unfold factor
    exact hpow.trans ((le_mul_of_one_le_left (by positivity) (by linarith)).trans
      (le_mul_of_one_le_right (by positivity) hT))
  have hu : 3*(n:ℝ)^2 ≤ (32*(n:ℝ))^5 := by
    apply le_trans _ (pow_le_pow_right₀ (show (1:ℝ) ≤ 32*n by linarith)
      (show 2 ≤ (5:ℕ) by norm_num))
    nlinarith [sq_nonneg (n:ℝ)]
  calc
    _ ≤ 1*(1+2*n*z) := mul_le_mul_of_nonneg_right (rpow_le_one hz hz1 hb) (by positivity)
    _ ≤ 3*n := by nlinarith
    _ = (n:ℝ)⁻¹ * (3*(n:ℝ)^2) := by field_simp
    _ ≤ _ := mul_le_mul hlo hu (by positivity) ((inv_pos.mpr hnp).le.trans hlo)

/-- This estimate is pointwise. After integration Wang's moment bound
absorbs the second summand without any tail-distribution regularity. -/
theorem envelope {n : ℕ} (hn : 2 ≤ n) {x R b T : ℝ} (hx : 0 ≤ x) (hxr : x ≤ R)
    (hr : R ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (ht : (n:ℝ)*(1-R) + log (32*n) ≤ T) :
    x^(n-1) * ((1-x)^b * (1+2*n*(1-x))) ≤
      factor n b T * (x^(n-1) + R^(n-1)/(32*(n:ℝ))^3) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0:ℝ) < n := by linarith
  have hz := sub_nonneg.mpr (hxr.trans hr)
  have hR := hx.trans hxr
  have hnr := mul_nonneg hnp.le (sub_nonneg.mpr hr)
  have hT : 1 ≤ T := by linarith [one_le_log hn2]
  have htp : 0 < T := by linarith
  have hf : 0 ≤ factor n b T := by unfold factor; positivity
  rcases le_total (n*(1-x)) (16*T) with h|h
  · rw [mul_comm (x^(n-1)) _]
    exact mul_le_mul (factor_small hn hz hb hT h)
      (le_add_of_nonneg_right (by positivity)) (by positivity) hf
  · have htail := large_gap hn hx hxr hr (by linarith)
    have hlarge := factor_large hn hz (show 1-x ≤ 1 by linarith) hb hb' hT
    apply (mul_le_mul htail hlarge (by positivity) (by positivity)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (pow_nonneg hx (n-1))) hf)
    exact le_of_eq (by field_simp)


/-! ### Integrating over the zero measure -/

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] [SecondCountableTopology X]

private theorem isInt {Y : Type} [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [CompactSpace Y] {μ : Measure Y} [IsFiniteMeasure μ]
    {f : Y → ℝ} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def moment (μ : Measure X) (x : X → ℝ) (n : ℕ) := ∫ u, x u ^ n ∂μ

def H (μ : Measure X) (x : X → ℝ) (n : ℕ) :=
  ∑ i ∈ range (n+1), moment μ x i * moment μ x (n-i)

omit [SecondCountableTopology X] in
theorem H_int (μ : Measure X) [IsProbabilityMeasure μ] {x : X → ℝ} (hf : Continuous x)
    {n : ℕ} (hn : 0 < n) :
    H μ x (n-1) = ∫ u, ∫ v, conv n (x u) (x v) ∂μ ∂μ := by
  unfold H moment conv
  rw [Nat.sub_add_cancel hn]
  have hi (u : X) :
      (∫ v, ∑ i ∈ range n, x u ^ i * x v ^ (n-1-i) ∂μ)
        = ∑ i ∈ range n, x u ^ i * (∫ v, x v ^ (n-1-i) ∂μ) := by
    rw [integral_finset_sum (range n) (fun _ _ => isInt (by fun_prop))]
    simp only [integral_const_mul]
  simp_rw [hi]
  rw [integral_finset_sum (range n) (fun _ _ => isInt (by fun_prop))]
  simp only [integral_mul_const]

/-- Fubini, including atomic zero measures. -/
theorem H_bound (μ : Measure X) [IsProbabilityMeasure μ] {x : X → ℝ} (hf : Continuous x)
    (hx : ∀ u, x u ∈ Ico (0:ℝ) 1) {n : ℕ} (hn : 0 < n) :
    H μ x (n-1) - H μ x n ≤ 2 * ∫ u, ∫ v, upper n (x u) (x v) ∂μ ∂μ := by
  let c (k : ℕ) (u v : X) := conv k (x u) (x v)
  let a (u v : X) := upper n (x u) (x v)
  have hc (k : ℕ) : Continuous (Function.uncurry (c k)) := by
    unfold c Function.uncurry conv
    fun_prop
  have ha : Continuous (Function.uncurry a) := by
    unfold a Function.uncurry upper
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro uv
      exact (add_pos (sub_pos.mpr (hx _).2) (sub_pos.mpr (hx _).2)).ne'
  have ci (k : ℕ) : Integrable (Function.uncurry (c k)) (μ.prod μ) := isInt (hc k)
  have ai : Integrable (Function.uncurry a) (μ.prod μ) := isInt ha
  have hi := H_int μ hf (Nat.succ_pos n)
  rw [Nat.succ_sub_one] at hi
  rw [H_int μ hf hn, hi]
  change (∫ u, ∫ v, c n u v ∂μ ∂μ) - (∫ u, ∫ v, c (n+1) u v ∂μ ∂μ) ≤
    2 * ∫ u, ∫ v, a u v ∂μ ∂μ
  rw [two_mul]
  conv_rhs => rhs; rw [integral_integral_swap ai]
  have hu : Integrable (fun u => ∫ v, a u v ∂μ) μ := ai.integral_prod_left
  have hv : Integrable (fun u => ∫ v, a v u ∂μ) μ := ai.integral_prod_right
  have hh (k : ℕ) : Integrable (fun u => ∫ v, c k u v ∂μ) μ := (ci k).integral_prod_left
  rw [← integral_sub (hh n) (hh (n+1)), ← integral_add hu hv]
  apply integral_mono ((hh n).sub (hh (n+1))) (hu.add hv)
  intro u
  have ic (k : ℕ) : Integrable (c k u) μ :=
    isInt ((hc k).comp (continuous_const.prodMk continuous_id))
  have ia : Integrable (a u) μ :=
    isInt (ha.comp (continuous_const.prodMk continuous_id))
  have ib : Integrable (fun v => a v u) μ :=
    isInt (ha.comp (continuous_id.prodMk continuous_const))
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [← integral_sub (ic n) (ic (n+1)), ← integral_add ia ib]
  apply integral_mono ((ic n).sub (ic (n+1))) (ia.add ib)
  intro v
  exact pair_kernel hn ⟨(hx u).1, (hx u).2.le⟩ ⟨(hx v).1, (hx v).2.le⟩


omit [SecondCountableTopology X] in
theorem field_kernel (μ : Measure X) [IsProbabilityMeasure μ] {x : X → ℝ}
    (hf : Continuous x) (hx : ∀ u, x u ∈ Ico (0:ℝ) 1) (u : X)
    {b M : ℝ} (n : ℕ)
    (hfield : (∫ v, 1/(1 - x u * x v) ∂μ) ≤ M * (1-x u)^(b-1)) :
    (∫ v, upper n (x u) (x v) ∂μ) ≤
      M * (x u^(n-1) * ((1-x u)^b * (1+2*n*(1-x u)))) := by
  let z := 1 - x u
  have hz : 0 < z := sub_pos.mpr (hx u).2
  have hz1 : z ≤ 1 := sub_le_self _ (hx u).1
  have hzu (v : X) : 0 < 1-x u*x v := by
    have hu := (hx u).1
    have hu' := (hx u).2
    have hv := (hx v).2
    nlinarith
  have h1 : (∫ v, 1/(z+(1-x v)) ∂μ) ≤ M * z^(b-1) := by
    apply le_trans _ hfield
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun v => by
        have h := sub_pos.mpr (hx v).2
        simp only [Pi.zero_apply]
        positivity
    · apply isInt
      exact continuous_const.div (by fun_prop) fun v => (hzu v).ne'
    · apply Filter.Eventually.of_forall
      intro v
      have h := resolvent hz (sub_nonneg.mpr (hx v).2.le) hz1
      rwa [show z+(1-x v)-z*(1-x v) = 1-x u*x v by unfold z; ring] at h
  have hxu := (hx u).1
  let a := x u^(n-1) * (1+2*n*z)
  have heq : ∀ v, upper n (x u) (x v) = z * a * (1/(z+(1-x v))) := by
    intro v
    unfold upper a z
    ring
  simp_rw [heq]
  rw [integral_const_mul]
  have ha : 0 ≤ a := by unfold a; positivity
  apply (mul_le_mul_of_nonneg_left h1 (mul_nonneg hz.le ha)).trans
  have hz' : z * z^(b-1) = z^b := by
    rw [mul_comm, ← rpow_add_one hz.ne', sub_add_cancel]
  change z * a * (M * z^(b-1)) ≤ M * (x u^(n-1) * (z^b * (1+2*n*z)))
  rw [← hz']
  unfold a
  exact le_of_eq (by ring)


/-- The subcritical measure estimate. The field input is written directly
as a resolvent bound at s=x. M is its constant. The reader can take X
to be the compact interval [0,R], with x the inclusion. -/
theorem finite_pair (μ : Measure X) [IsProbabilityMeasure μ] {x : X → ℝ}
    (hf : Continuous x) {R b M T : ℝ} (hR : R < 1) (hx : ∀ u, x u ∈ Icc (0:ℝ) R)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hm : 0 ≤ M) {n : ℕ} (hn : 2 ≤ n)
    (ht : (n:ℝ)*(1-R) + log (32*n) ≤ T)
    (hfield : ∀ u, (∫ v, 1/(1-x u*x v) ∂μ) ≤ M * (1-x u)^(b-1))
    (hwang : R^(n-1)/(32*(n:ℝ))^3 ≤ moment μ x (n-1)) :
    H μ x (n-1) - H μ x n ≤ 4*M*factor n b T * moment μ x (n-1) := by
  have hx' (u : X) : x u ∈ Ico (0:ℝ) 1 := ⟨(hx u).1, (hx u).2.trans_lt hR⟩
  let W := R^(n-1)/(32*(n:ℝ))^3
  have hi : Integrable (fun u => x u^(n-1)) μ := isInt (by fun_prop)
  have hc : Integrable (fun _u : X => W) μ := integrable_const _
  have hu : (∫ u, ∫ v, upper n (x u) (x v) ∂μ ∂μ) ≤
      ∫ u, M * (factor n b T * (x u^(n-1) + W)) ∂μ := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall fun u => integral_nonneg fun v =>
        upper_nonneg n (hx u).1 (hx' u).2.le (hx' v).2.le
    · exact ((hi.add hc).const_mul _).const_mul _
    · apply Filter.Eventually.of_forall
      intro u
      apply (field_kernel μ hf hx' u n (hfield u)).trans
      exact mul_le_mul_of_nonneg_left (envelope hn (hx u).1 (hx u).2 hR.le hb hb' ht) hm
  rw [integral_const_mul, integral_const_mul, integral_add hi hc] at hu
  have hW : (∫ _u : X, W ∂μ) = W := by simp
  rw [hW] at hu
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht0 : 0 < T := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hR.le)
    linarith [one_le_log hn2]
  have hfac : 0 ≤ factor n b T := by unfold factor; positivity
  apply (H_bound μ hf hx' (show 0 < n by omega)).trans
  apply (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans
  change 2 * (M * (factor n b T * (moment μ x (n-1) + W))) ≤ _
  change W ≤ moment μ x (n-1) at hwang
  linarith only [mul_le_mul_of_nonneg_left hwang
    (show 0 ≤ M * factor n b T by positivity)]

/-- Row derivative estimate from the coefficient inequalities. -/
theorem finite_row (μ : Measure X) [IsProbabilityMeasure μ] {x : X → ℝ}
    (hf : Continuous x) {R b M T D s : ℝ} (hR : R < 1) (hx : ∀ u, x u ∈ Icc (0:ℝ) R)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hm : 0 ≤ M) {n : ℕ} (hn : 2 ≤ n)
    (ht : (n:ℝ)*(1-R) + log (32*n) ≤ T)
    (hfield : ∀ u, (∫ v, 1/(1-x u*x v) ∂μ) ≤ M * (1-x u)^(b-1))
    (hwang : R^(n-1)/(32*(n:ℝ))^3 ≤ moment μ x (n-1))
    (hp : 0 < moment μ x n)
    (hratio : moment μ x (n-1) ≤ D * moment μ x n)
    (hder : |s| * moment μ x n ≤ 3 * (H μ x (n-1) - H μ x n)) :
    |s| ≤ (12*M*D*(33*(16:ℝ)^b)) * (n:ℝ)^(-b) * T^(b+1) := by
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast hn
  have ht0 : 0 < T := by
    have := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sub_nonneg.mpr hR.le)
    linarith [one_le_log hn2]
  have hfac : 0 ≤ factor n b T := by unfold factor; positivity
  have h := finite_pair μ hf hR hx hb hb' hm hn ht hfield hwang
  apply le_of_mul_le_mul_right _ hp
  apply hder.trans
  apply (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hratio
    (by positivity))) (by norm_num : (0:ℝ) ≤ 3)).trans
  unfold factor
  exact le_of_eq (by ring)


omit [SecondCountableTopology X] in
theorem ratio (μ : Measure X) [IsProbabilityMeasure μ] {x : X → ℝ}
    (hf : Continuous x) (hx : ∀ u, 0 ≤ x u) {d : ℝ} (hd : 0 < d)
    (hfirst : d ≤ moment μ x 1) {n : ℕ} (hn : 0 < n) :
    moment μ x (n-1) ≤ d⁻¹ * moment μ x n := by
  have hc : d ≤ ∫ u, x u ∂μ := by simpa [moment] using hfirst
  have hi : Integrable x μ := isInt hf
  have hj : Integrable (fun u => x u^(n-1)) μ := isInt (by fun_prop)
  have hk : Integrable (fun u => x u^n) μ := isInt (by fun_prop)
  have hu : (∫ u, d * x u^(n-1) + x u * d^(n-1) ∂μ)
      ≤ (∫ u, x u^n + d^n ∂μ) := by
    apply integral_mono ((hj.const_mul _).add (hi.mul_const _)) (hk.add (integrable_const _))
    intro u
    have h : 0 ≤ (x u-d)*(x u^(n-1)-d^(n-1)) := by
      rcases le_total d (x u) with h|h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (pow_le_pow_left₀ hd.le h _))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
          (sub_nonpos.mpr (pow_le_pow_left₀ (hx u) h _))
    have ha (a : ℝ) : a^n = a*a^(n-1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    simp only [Pi.add_apply]
    linarith only [h, ha d, ha (x u)]
  rw [integral_add (hj.const_mul _) (hi.mul_const _), integral_add hk (integrable_const _),
      integral_const_mul, integral_mul_const, show (∫ _u : X, d^n ∂μ) = d^n by simp] at hu
  rw [le_inv_mul_iff₀ hd]
  unfold moment
  have he : d^n = d*d^(n-1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  linarith only [hu, he, mul_le_mul_of_nonneg_right hc (pow_nonneg hd.le (n-1))]

/-- At each interior point we require only the input data for the
corresponding row n. R is the upper endpoint of the zero measure, x
is the coordinate on its containing interval [0,R]. -/
structure Row (g b M d : ℝ) (n : ℕ) (s : ℝ) where
  R : ℝ
  R_lt : R < 1
  gap : 1 - R ≤ g
  μ : Measure (Icc (0:ℝ) R)
  prob : IsProbabilityMeasure μ
  first : d ≤ moment μ Subtype.val 1
  pos : 0 < moment μ Subtype.val n
  wang : R^(n-1)/(32*(n:ℝ))^3 ≤ moment μ Subtype.val (n-1)
  field : ∀ u : Icc (0:ℝ) R,
    (∫ v, 1/(1-(u:ℝ)*(v:ℝ)) ∂μ) ≤ M * (1-(u:ℝ))^(b-1)
  pair : |s| * moment μ Subtype.val n ≤
    3 * (H μ Subtype.val (n-1) - H μ Subtype.val n)

def rowConst (M d b : ℝ) := 12*M*d⁻¹*(33*(16:ℝ)^b)

theorem Row.bound {g b M d s : ℝ} {n : ℕ} (h : Row g b M d n s)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hm : 0 ≤ M) (hd : 0 < d) (hn : 2 ≤ n) :
    |s| ≤ rowConst M d b * (n:ℝ)^(-b) * (n*g+log (32*n))^(b+1) := by
  letI := h.prob
  have hratio := ratio h.μ continuous_subtype_val (fun u => u.property.1) hd h.first
      (show 0 < n by omega)
  exact finite_row h.μ continuous_subtype_val h.R_lt (fun u => u.property) hb hb' hm hn
    (add_le_add_right (mul_le_mul_of_nonneg_left h.gap (Nat.cast_nonneg n)) _)
    h.field h.wang h.pos hratio h.pair

/-- Power law upper bound on the magnitude of every negative
supporting slope. The cost B may be evaluated at the critical point
if the interval extends into the ordered region. The same constants
work at every starting point satisfying the hypotheses. -/
theorem power_speed {g r M d a b A B s : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hr : 1/15 < r) (hr1 : r ≤ 1/3) (hm : 0 ≤ M) (hd : 0 < d)
    (hab : a ≤ b) (hcut : b ≤ a + width g r)
    (supp : B ≤ A - s * width g r + (3/4) * width g r ^ 2)
    (approx : ∀ n : ℕ, 2 ≤ n → ∃ f f' : ℝ → ℝ,
      A ≤ f a ∧ f b ≤ B + 3 * log (32*n)/n ∧
      (∀ u ∈ Icc a b, HasDerivWithinAt f (f' u) (Icc a b) u) ∧
      (∀ u ∈ Ico a b, Nonempty (Row g ((1+3*r)/2) M d n (f' u)))) :
    s ≤ ((301 + 3*rowConst M d ((1+3*r)/2)*(loss r)^((3+3*r)/2)) *
      (1 + 1/((1+r)/2-8/15))) * g ^ ((8:ℝ)/15) := by
  have hr0 : 0 < r := by linarith
  have hC : 0 ≤ rowConst M d ((1+3*r)/2) := by unfold rowConst; positivity
  have hp := loss_pos hr0
  rw [mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (width_power hg hg1 hr) (by positivity))
  apply transfer hg hg1 hr0 (by linarith) hC hab hcut supp
  intro n hn
  obtain ⟨f, f', ha, hb, hder, hrow⟩ := approx n hn
  refine ⟨f, f', ha, hb, hder, ?_⟩
  intro u hu
  obtain ⟨row⟩ := hrow u hu
  have h := row.bound (by linarith) (by linarith) hm hd hn
  rwa [show (1+3*r)/2+1 = (3+3*r)/2 by ring] at h

end EdgeMoment

