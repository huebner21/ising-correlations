import TetraGeometry
import TetraRectangle

/-! The minimum for three pair products associated to four points.
The conclusion holds in any real inner product space given the shape hypotheses.
The last theorem checks the polynomial comparison in the separate 2D formula. -/
namespace Tetrahedron
open TetraGeometry TetraShape

theorem at_points {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {p : ℝ} (hp : 0 < p) {f : Shape} {M : Hessian}
    (h : TetraBridge.Data (fun u : ℝ => u ^ ((-1:ℝ)/p)) f M)
    {x y z : V} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    let a := pairProduct p x y z
    let b := pairProduct p y z x
    let c := pairProduct p z x y
    f 1 1 1 / 3 ≤ f a b c / (a+b+c) ∧
    (f a b c / (a+b+c) = f 1 1 1 / 3 ↔
      dist (invert x) (invert y) = dist (invert y) (invert z) ∧
      dist (invert y) (invert z) = dist (invert z) (invert x)) := by
  have hh : Feasible (fun u : ℝ => u ^ ((-1:ℝ)/p))
      (pairProduct p x y z) (pairProduct p y z x) (pairProduct p z x y) :=
    feasible hp hx hy hz hxy hyz hzx
  have res := TetraBridge.from_folded_limits hp h hh
  exact ⟨res.1, res.2.trans (equal_pairs_iff hp hx hy hz)⟩

theorem planar_control {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (1:ℝ)/6 ≤ (a^4+b^4+c^4)/(2*(a*b+b*c+c*a)^2) ∧
    ((a^4+b^4+c^4)/(2*(a*b+b*c+c*a)^2) = (1:ℝ)/6 ↔ a=b ∧ b=c) := by
  have hpos : 0 < 2*(a*b+b*c+c*a)^2 := by positivity
  have hs : (a^2+b^2+c^2)^2 ≤ 3*(a^4+b^4+c^4) := by
    nlinarith [sq_nonneg (a^2-b^2),sq_nonneg (b^2-c^2),sq_nonneg (a^2-c^2)]
  have h1 : a*b+b*c+c*a ≤ a^2+b^2+c^2 := by
    nlinarith [sq_nonneg (a-b),sq_nonneg (b-c),sq_nonneg (c-a)]
  have h2 : (a*b+b*c+c*a)^2 ≤ (a^2+b^2+c^2)^2 :=
    pow_le_pow_left₀ (by positivity) h1 2
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  constructor
  · intro he
    rw [div_eq_iff hpos.ne'] at he
    have hu : a*b+b*c+c*a = a^2+b^2+c^2 := by
      by_contra hn
      have hh := pow_lt_pow_left₀ (lt_of_le_of_ne h1 hn) (by positivity) (show (2:ℕ) ≠ 0 by decide)
      linarith
    have hz : (a-b)^2+(b-c)^2+(c-a)^2 = 0 := by nlinarith
    have hz1 : (a-b)^2 = 0 := by nlinarith [sq_nonneg (b-c),sq_nonneg (c-a),sq_nonneg (a-b)]
    have hz2 : (b-c)^2 = 0 := by nlinarith [sq_nonneg (b-c),sq_nonneg (c-a),sq_nonneg (a-b)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp hz1),sub_eq_zero.mp (sq_eq_zero_iff.mp hz2)⟩
  · rintro ⟨rfl,rfl⟩
    rw [div_eq_iff hpos.ne']
    ring
end Tetrahedron
