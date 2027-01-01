import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Filter Topology

noncomputable section
namespace FourStability
def var (a b c x y z : ℝ) :=
  a*b*(x-y)^2 + b*c*(y-z)^2 + c*a*(z-x)^2
def loss (a b c x y z : ℝ) :=
  (a*x + b*y + c*z)/(a+b+c)^2 - (a/x + b/y + c/z)⁻¹

/-- Two least-squares identities yield both directions without differentiation. -/
theorem variance_bound {a b c x y z lo hi : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hl : 0 < lo) (h₁ : lo ≤ x) (h₂ : lo ≤ y) (h₃ : lo ≤ z)
    (k₁ : x ≤ hi) (k₂ : y ≤ hi) (k₃ : z ≤ hi) :
    var a b c x y z / (a+b+c)^3 ≤ hi * loss a b c x y z ∧
    lo * loss a b c x y z ≤ var a b c x y z / (a+b+c)^3 := by
  let m := a+b+c
  let q := a/x + b/y + c/z
  let A := a*x + b*y + c*z
  let h := m/q
  let t := A/m
  have hx := lt_of_lt_of_le hl h₁
  have hy := lt_of_lt_of_le hl h₂
  have hz := lt_of_lt_of_le hl h₃
  have hm : 0 < m := by unfold m; positivity
  have hq : 0 < q := by unfold q; positivity
  let P (u : ℝ) := a*(x-u)^2+b*(y-u)^2+c*(z-u)^2
  let R (u : ℝ) := a*(x-u)^2/x+b*(y-u)^2/y+c*(z-u)^2/z
  have hp (u : ℝ) : P u * m = var a b c x y z + (A-m*u)^2 := by
    unfold P var A m
    ring
  have hr (u : ℝ) : R u = A - 2*m*u + q*u^2 := by
    unfold R A m q
    field_simp
    ring
  have pt : P t * m = var a b c x y z := by
    rw [hp, show A - m*t = 0 by unfold t; field_simp; ring]
    ring
  have ph : var a b c x y z ≤ P h * m := by
    rw [hp]; exact le_add_of_nonneg_right (sq_nonneg _)
  have rt : R h ≤ R t := by
    rw [hr, hr, ← sub_nonneg]
    rw [show A - 2*m*t + q*t^2 - (A - 2*m*h + q*h^2) = q*(t-h)^2 by
          unfold h; field_simp; ring]
    positivity
  have rh : loss a b c x y z = R h / m^2 := by
    change A/m^2 - q⁻¹ = _
    rw [hr]
    unfold h
    field_simp
    ring
  have eq : var a b c x y z / m^3 = P t / m^2 := by
    rw [← pt]; field_simp
  have f {d p l : ℝ} (hd : 0 < d) (hp' : 0 ≤ p) (e : d ≤ l) :
      p ≤ l*(p/d) := by
    rw [← mul_div_assoc, le_div_iff₀ hd, mul_comm p]
    exact mul_le_mul_of_nonneg_right e hp'
  have k {d p l : ℝ} (hd : 0 < d) (hp' : 0 ≤ p) (e : l ≤ d) :
      l*(p/d) ≤ p := by
    rw [← mul_div_assoc, div_le_iff₀ hd, mul_comm p]
    exact mul_le_mul_of_nonneg_right e hp'
  rw [rh, eq, ← mul_div_assoc, ← mul_div_assoc]
  constructor
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have hpt : P t ≤ P h := (mul_le_mul_iff_left₀ hm).mp (pt.trans_le ph)
    apply hpt.trans
    unfold P R
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add (f hx (by positivity) k₁) (f hy (by positivity) k₂))
      (f hz (by positivity) k₃)
  · apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    apply (mul_le_mul_of_nonneg_left rt hl.le).trans
    unfold P R
    rw [mul_add,mul_add]
    exact add_le_add (add_le_add (k hx (by positivity) h₁) (k hy (by positivity) h₂))
      (k hz (by positivity) h₃)

theorem cycle (u v w x y z : ℝ) (hw : u+v+w = 1) :
    var (v*w) (w*u) (u*v) x y z + var (w*u) (u*v) (v*w) x y z +
      var (u*v) (v*w) (w*u) x y z =
    u*v*w*((x-y)^2+(y-z)^2+(z-x)^2) := by
  unfold var
  calc
    _ = u*v*w*((x-y)^2+(y-z)^2+(z-x)^2)*(u+v+w) := by ring
    _ = _ := by rw [hw, mul_one]
end FourStability
