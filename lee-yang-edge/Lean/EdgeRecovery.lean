import EdgeCentral
import EdgeLimits

open Real Filter Topology
noncomputable section
namespace EdgeWindow

/-- The measured squared angle and the two-order rate. -/
def raw (r b : ℝ) : ℝ := -log b / r
def two (r b d : ℝ) : ℝ := -log (d / b) / r

/-- The two error bounds and the signed obstruction for a single entry. -/
structure Estimates (r b d a B c : ℝ) : Prop where
  positive : 0 < a
  raw_err : |raw r b - a| ≤ 32*B*(a*a^((1:ℝ)/15)+log (2*r)/r)
  floor : c*log r - 32*B*log (2+r*a) ≤ r*(raw r b-a)
  nonneg : 0 ≤ raw r b
  double : |two r b d - a| ≤ 32*B*(a*a^((1:ℝ)/15)+log (2+r*a)/r)

private lemma err {r a x y B : ℝ} (hr : 0 < r)
    (h : |x - r*a| ≤ 32*B*(r*(a*a^((1:ℝ)/15))+y)) :
    |x/r - a| ≤ 32*B*(a*a^((1:ℝ)/15)+y/r) := by
  rw [show x/r-a=(x-r*a)/r by field_simp, abs_div, abs_of_pos hr, div_le_iff₀ hr]
  convert h using 1
  field_simp

theorem estimate {r b d a B c M T : ℝ}
    (hr : 1 ≤ r) (ha : 0 < a) (ha1 : a ≤ 1) (hB : 1 ≤ B)
    (u : Entry r b M a B) (v : Entry (2*r) d T a B)
    (hm : -B*log (2*r) ≤ log M) (hm1 : log M ≤ 0)
    (hc : log M ≤ B*L r a - c*log r) (ht : |log M - log T| ≤ 1) :
    Estimates r b d a B c := by
  have r0 : 0 < r := by linarith
  have b0 : 0 < B := by linarith
  have lu := abs_le.mp u.close
  have lv := abs_le.mp v.close
  have wl := mul_le_mul_of_nonneg_left (L_le_W r0.le ha.le) b0.le
  have hl := le_mul_of_one_le_left (L_pos r0.le ha.le).le hB
  have big := L_ge r0.le ha.le
  have ord := mul_le_mul_of_nonneg_left (L_order hr ha.le ha1) b0.le
  have size := mul_le_mul_of_nonneg_left (W_dbl r0.le ha.le) b0.le
  have ne := mul_nonneg b0.le (mul_nonneg r0.le
    (mul_nonneg ha.le (Real.rpow_nonneg ha.le ((1:ℝ)/15))))
  refine ⟨ha,?_,?_,div_nonneg (neg_nonneg.mpr (log_nonpos u.pos.le u.cap)) r0.le,?_⟩
  · apply err r0
    unfold W at lu wl
    apply abs_le.mpr
    constructor <;> linarith [half_log_two]
  · change c*log r - 32*B*L r a ≤ r*(-log b/r-a)
    rw [mul_sub,mul_div_cancel₀ _ r0.ne']
    linarith [half_log_two,u.oneway]
  · unfold two
    apply err r0
    rw [log_div v.pos.ne' u.pos.ne']
    change _ ≤ 32*B*W r a
    apply abs_le.mpr
    constructor <;> linarith [half_log_two,(abs_le.mp ht).1,(abs_le.mp ht).2]

/-- Joint data at two orders, with the same rank fraction q and squared edge a.
    This type contains no estimate of the central entry other than its cap. -/
structure Pair (n j : ℕ) (b d : ℕ → ℝ) (a B c : ℝ) where
  q : ℝ
  p : ℝ
  s : ℝ
  Q : ℝ
  P : ℝ
  S : ℝ
  M : ℝ
  T : ℝ
  U : ℝ
  V : ℝ
  A : ℝ
  first : Window n j b q p a Q P M T A B
  second : Window (2*n) (2*j) d q s a Q S U V A B
  free : -B*log (2*(n:ℝ)) ≤ log M
  unit : log M ≤ 0
  field : log M ≤ B*L n a - c*log n
  ghs : |log M - log U| ≤ 1

theorem Pair.bound {n j : ℕ} {b d : ℕ → ℝ} {a B c : ℝ} (h : Pair n j b d a B c) :
    Estimates n (b j) (d (2*j)) a B c := by
  have h2 := central h.second
  push_cast at h2
  exact estimate h.first.hn h.first.ha h.first.ha1 h.first.constants.one
    (central h.first) h2 h.free h.unit h.field h.ghs

/-- The joint-limit conclusions of Theorem 1 from the two binomial rows
    and physical input data. No uniformity of a pointwise rate limit is assumed. -/
theorem recovery {a : ℕ → ℝ} {j : ℕ → ℕ} {b d : ℕ → ℕ → ℝ} {B c : ℝ}
    (hc : 0 < c) (hB : 0 < B) (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, Nonempty (Pair n (j n) (b n) (d n) (a n) B c)) :
    (Tendsto (fun n : ℕ => √(raw n (b n (j n))) / √(a n)) atTop (𝓝 1) ↔
      Tendsto (fun n : ℕ => (n:ℝ)*a n/log n) atTop atTop) ∧
    (Tendsto (fun n : ℕ => (n:ℝ)*a n) atTop atTop →
      Tendsto (fun n : ℕ => two n (b n (j n)) (d n (2*j n)) / a n) atTop (𝓝 1)) := by
  have hb : ∀ᶠ n : ℕ in atTop, Estimates n (b n (j n)) (d n (2*j n)) (a n) B c :=
    h.mono (fun _ u => u.elim Pair.bound)
  have hp := hb.mono (fun _ u => u.positive)
  have hC : 0 < 32*B := by positivity
  exact ⟨EdgeLimits.raw_root_iff hc hC ha hp (hb.mono (fun _ u => u.raw_err))
    (hb.mono (fun _ u => u.floor)) (hb.mono (fun _ u => u.nonneg)),
    EdgeLimits.doubled hC ha hp (hb.mono (fun _ u => u.double))⟩
end EdgeWindow
