import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

open Real Set Filter Topology
noncomputable section
namespace Edge

def X (p : ℝ) := -log (1-p)
def V (p : ℝ) := log p + X p
def D (p q : ℝ) := p * log (p/q) + (1-p) * log ((1-p)/(1-q))
def bond (x : ℝ) := 1 - exp (-x)
def v (x : ℝ) := log (exp x - 1)

lemma X_pos {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 0 < X p :=
  neg_pos.mpr (Real.log_neg (sub_pos.mpr hp.2) (sub_lt_self _ hp.1))

lemma bond_mem {x : ℝ} (hx : 0 < x) : bond x ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx)),
    sub_lt_self _ (Real.exp_pos _)⟩

@[simp] lemma X_bond (x : ℝ) : X (bond x) = x := by
  simp [X, bond]

lemma bond_X {p : ℝ} (hp : p < 1) : bond (X p) = p := by
  simp [bond,X,exp_log (sub_pos.mpr hp)]

lemma v_X {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : v (X p) = V p := by
  have ha := sub_pos.mpr hp.2
  have eq : exp (X p) - 1 = p/(1-p) := by
    rw [X, exp_neg, exp_log ha]
    field_simp
    ring
  rw [v, eq, Real.log_div hp.1.ne' ha.ne', V, X]
  ring

lemma deriv_v {x : ℝ} (hx : 0 < x) : HasDerivAt v (1 / bond x) x := by
  have he := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  convert ((Real.hasDerivAt_exp x).sub_const 1).log he.ne' using 1
  unfold bond
  rw [exp_neg]
  field_simp

lemma X_strict : StrictMonoOn X (Ioo (0:ℝ) 1) := by
  intro p hp q hq h
  exact neg_lt_neg (Real.log_lt_log (sub_pos.mpr hq.2) (by linarith))

lemma V_strict : StrictMonoOn V (Ioo (0:ℝ) 1) := by
  intro p hp q hq h
  exact add_lt_add (Real.log_lt_log hp.1 h) (X_strict hp hq h)

lemma X_control {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1)
    (_h : p ≤ q) : X q - X p ≤ (q-p)/(1-q) := by
  have ha := sub_pos.mpr hp.2
  have hb := sub_pos.mpr hq.2
  calc
    _ = log ((1-p)/(1-q)) := by rw [Real.log_div ha.ne' hb.ne',X,X]; ring
    _ ≤ _ := (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans (by
      apply le_of_eq
      field_simp
      ring)

lemma D_X {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    D p q = X q - X p - p * (V q - V p) := by
  rw [D,Real.log_div hp.1.ne' hq.1.ne',Real.log_div (sub_pos.mpr hp.2).ne'
    (sub_pos.mpr hq.2).ne']
  unfold V X
  ring

lemma log_gap {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hp1 : p ≤ 1) (hq1 : q ≤ 1) :
    (p-q)^2/4 ≤ p * log (p/q) - p + q := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (div_pos hq hp))
  rw [Real.log_sqrt (div_pos hq hp).le,Real.log_div hq.ne' hp.ne',
      Real.sqrt_div hq.le] at h
  have h' := mul_le_mul_of_nonneg_left h hp.le
  rw [Real.log_div hp.ne' hq.ne']
  have eq : p * (√q / √p - 1) = √p * √q - p := by
    rw [mul_sub, mul_one, ← mul_div_assoc, div_eq_iff (Real.sqrt_pos.mpr hp).ne' |>.mpr
      (show p * √q = √p * √q * √p by nlinarith [congrArg (· * √q) (Real.sq_sqrt hp.le)])]
  rw [eq] at h'
  have sp := Real.sq_sqrt hp.le
  have sq := Real.sq_sqrt hq.le
  have a : √p ≤ 1 := by nlinarith
  have b : √q ≤ 1 := by nlinarith
  have claim : (p-q)^2 ≤ 4 * (√p-√q)^2 := by
    have t : p - q = (√p-√q)*(√p+√q) := by nlinarith
    rw [t, mul_pow, mul_comm 4]
    exact mul_le_mul_of_nonneg_left (by nlinarith [Real.sqrt_nonneg p,Real.sqrt_nonneg q])
      (sq_nonneg _)
  nlinarith

lemma D_lower {p q : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) (hq : q ∈ Ioo (0:ℝ) 1) :
    (p-q)^2/2 ≤ D p q := by
  unfold D
  linarith [log_gap hp.1 hq.1 hp.2.le hq.2.le,
    log_gap (sub_pos.mpr hp.2) (sub_pos.mpr hq.2) (sub_le_self 1 hp.1.le)
      (sub_le_self 1 hq.1.le)]

theorem concave_v : ConcaveOn ℝ (Ioi (0:ℝ)) v := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ Ioi (0:ℝ) := convex_Ioi _ hx hy ha hb hab
  have tangent : ∀ t ∈ Ioi (0:ℝ), bond z * (v t - v z) ≤ t-z := by
    intro t ht
    have u := D_lower (bond_mem hz) (bond_mem ht)
    rw [D_X (bond_mem hz) (bond_mem ht),X_bond,X_bond,
      ← v_X (bond_mem ht),← v_X (bond_mem hz),X_bond,X_bond] at u
    nlinarith [sq_nonneg (bond z - bond t)]
  apply le_of_mul_le_mul_left _ (bond_mem hz).1
  have t := add_le_add (mul_le_mul_of_nonneg_left (tangent x hx) ha)
    (mul_le_mul_of_nonneg_left (tangent y hy) hb)
  change bond z * (a * v x + b * v y) ≤ bond z * v z
  have eq : a*x+b*y=z := rfl
  linarith [congrArg (· * z) hab, congrArg (· * (bond z * v z)) hab]
end Edge

