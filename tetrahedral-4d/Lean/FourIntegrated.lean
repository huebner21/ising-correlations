import FourShape
import FourStability

open MeasureTheory FourShape FourStability
noncomputable section
namespace FourIntegrated

def density (p : ℝ × ℝ) :=
  p.1*p.2*third p / (p.2*third p+third p*p.1+p.1*p.2)^3
def spread (x y z : ℝ) := (x-y)^2+(y-z)^2+(z-x)^2
def delta (x y z : ℝ) (p : ℝ × ℝ) :=
  (x+y+z)*kernel 1 1 1 p - (kernel x y z p + kernel x y z (rotate p) +
    kernel x y z (rotate (rotate p)))

theorem orbit {x y z l h : ℝ} (hl : 0 < l) (h₁ : l ≤ x) (h₂ : l ≤ y)
    (h₃ : l ≤ z) (k₁ : x ≤ h) (k₂ : y ≤ h) (k₃ : z ≤ h)
    {p : ℝ × ℝ} (hp : p ∈ simplex) :
    density p * spread x y z ≤ h * delta x y z p ∧
    l * delta x y z p ≤ density p * spread x y z := by
  obtain ⟨hu,hv,hw⟩ := hp
  let a := p.2*third p
  let b := third p*p.1
  let c := p.1*p.2
  have ha : 0 < a := mul_pos hv hw
  have hb : 0 < b := mul_pos hw hu
  have hc : 0 < c := mul_pos hu hv
  have i := variance_bound ha hb hc hl h₁ h₂ h₃ k₁ k₂ k₃
  have j := variance_bound hb hc ha hl h₁ h₂ h₃ k₁ k₂ k₃
  have k := variance_bound hc ha hb hl h₁ h₂ h₃ k₁ k₂ k₃
  have D : delta x y z p = loss a b c x y z + loss b c a x y z + loss c a b x y z := by
    simp only [delta, kernel, third_rotate, div_one, show (rotate p).1=p.2 from rfl, show (rotate p).2=third p from rfl,
      show (rotate (rotate p)).1=third p from rfl, show (rotate (rotate p)).2 = p.1 from
      third_rotate p, loss, show p.2 * third p = a from rfl, show third p*p.1 = b from rfl,
      show p.1*p.2 = c from rfl, show b+c+a=a+b+c by ring, show c+a+b=a+b+c by ring]
    have t : (x+y+z)*(a+b+c)⁻¹ = (a*x+b*y+c*z)/(a+b+c)^2 +
        (b*x+c*y+a*z)/(a+b+c)^2 + (c*x+a*y+b*z)/(a+b+c)^2 := by
      field_simp
      ring
    rw [t]; ring
  have v := cycle p.1 p.2 (third p) x y z (by unfold third; ring)
  have V : density p * spread x y z = (var a b c x y z + var b c a x y z + var c a b x y z) /
        (a+b+c)^3 := by
    rw [show var a b c x y z + var b c a x y z + var c a b x y z =
        p.1*p.2*third p * spread x y z from v]
    exact div_mul_eq_mul_div _ _ _
  rw [V, D, add_div, add_div, mul_add, mul_add, mul_add, mul_add]
  rw [show b+c+a=a+b+c by ring] at j
  rw [show c+a+b=a+b+c by ring] at k
  exact ⟨add_le_add (add_le_add i.1 j.1) k.1, add_le_add (add_le_add i.2 j.2) k.2⟩

/-- Only the integral of the explicit Jacobian density is supplied. -/
theorem stability (mass : (∫ p in simplex, density p) = (1/2:ℝ))
    {x y z l h : ℝ} (hl : 0 < l) (h₁ : l ≤ x) (h₂ : l ≤ y)
    (h₃ : l ≤ z) (k₁ : x ≤ h) (k₂ : y ≤ h) (k₃ : z ≤ h) :
    spread x y z / (18*(x+y+z)*h) ≤ coefficient 1 1 1 - coefficient x y z ∧
    coefficient 1 1 1 - coefficient x y z ≤ spread x y z / (18*(x+y+z)*l) := by
  have hx := hl.trans_le h₁
  have hy := hl.trans_le h₂
  have hz := hl.trans_le h₃
  have hh := hx.trans_le k₁
  have hd : IntegrableOn density simplex := by
    by_contra ht
    have H := integral_undef ht
    rw [mass] at H
    norm_num at H
  have h₀ := kernel_integrable hx hy hz
  have ha := Integrable.const_mul center_integrable (x+y+z)
  have hb := Integrable.add h₀ (rotated_integrable h₀)
  have hc := hb.add (rotated_integrable (rotated_integrable h₀))
  have hi : IntegrableOn (delta x y z) simplex := ha.sub hc
  have t := Integrable.mul_const hd (spread x y z)
  have i := setIntegral_mono_on t (Integrable.const_mul hi h) simplex_open.measurableSet
    (fun p hp => (orbit hl h₁ h₂ h₃ k₁ k₂ k₃ hp).1)
  have j := setIntegral_mono_on (Integrable.const_mul hi l) t simplex_open.measurableSet
    (fun p hp => (orbit hl h₁ h₂ h₃ k₁ k₂ k₃ hp).2)
  have e : (∫ p in simplex, delta x y z p) =
      9*(x+y+z)*(coefficient 1 1 1 - coefficient x y z) := by
    unfold coefficient
    have H := integral_sub' ha hc
    change (∫ p in simplex, delta x y z p) = _ at H
    rw [H, integral_const_mul, integral_add' hb (rotated_integrable (rotated_integrable h₀)),
        integral_add' h₀ (rotated_integrable h₀), integral_rotate (rotated_integrable h₀), integral_rotate h₀]
    field_simp
    ring
  rw [integral_mul_const, mass, integral_const_mul, e] at i j
  rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor <;> linarith only [i,j]
end FourIntegrated
