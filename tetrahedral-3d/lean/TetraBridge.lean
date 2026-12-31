import TetraShape
import TetraFold

/-! Composition of the folded sign transfer with the scalar shape theorem.
All existence and identification statements about physical limits are inputs. -/
namespace TetraBridge
open TetraShape Filter Set Topology

/-- A specific mixed derivative arises as the iterated limit of folded
measurements after the indicated rectangle normalization. -/
def Recovered (q : ℝ) : Prop :=
  ∃ (sample : ℕ → ℕ → ℕ → ℕ → TetraFold.Experiment)
    (vol : ℕ → ℕ → ℕ → ℝ) (scaled : ℕ → ℕ → ℝ) (delta dx dy : ℕ → ℝ),
    (∀ k b n, Tendsto (fun v => (sample k b n v).value) atTop (𝓝 (vol k b n))) ∧
    (∀ k b, Tendsto (vol k b) atTop (𝓝 (scaled k b))) ∧
    (∀ k, Tendsto (scaled k) atTop (𝓝 (-delta k / 4))) ∧
    (∀ k, 0 < dx k) ∧ (∀ k, 0 < dy k) ∧
    Tendsto (fun k => delta k / (dx k * dy k)) atTop (𝓝 q)

theorem nonpos {q : ℝ} (h : Recovered q) : q ≤ 0 := by
  obtain ⟨sample,vol,scaled,delta,dx,dy,hv,hs,hp,hx,hy,hd⟩ := h
  exact TetraFold.mixed_limit sample vol scaled delta dx dy q hv hs hp hx hy hd

structure Data (L : ℝ → ℝ) (f : Shape) (M : Hessian) : Prop where
  scale : Homogeneous f
  regular : SecondOrder L f M
  folded : ∀ x y z, Strict L x y z →
    Recovered (M.xy x y z) ∧ Recovered (M.xz x y z) ∧ Recovered (M.yz x y z)
  swap : ∀ x y z : ℝ, f x z y = f x y z
  cyclic : ∀ x y z : ℝ, f x y z = f y z x
  gradient : ∃ a b c : ℝ, ∀ u v w : ℝ, HasDerivAt (line f 1 1 1 u v w) (a*u + b*v + c*w) 0
  boundary : ∀ x y z : ℝ, Ordered L x y z →
    ContinuousOn (line f x y z 0 (z-y) (y-z)) (Icc 0 1)
  analytic : AnalyticOnNhd ℝ (axis f) (Ioo 0 1)
  lower : ∀ t ∈ Ioo (0 : ℝ) 1, 1 + 2*t ≤ axis f t
  deficit : ∃ x y z : ℝ, Ordered L x y z ∧ f x y z < 3

theorem from_folded_limits {p : ℝ} (hp : 0 < p)
    {f : Shape} {M : Hessian}
    (h : Data (fun u : ℝ => u ^ ((-1:ℝ)/p)) f M)
    {x y z : ℝ} (hm : Feasible (fun u : ℝ => u ^ ((-1:ℝ)/p)) x y z) :
    Result f x y z := by
  have mix : Mixed (fun u : ℝ => u ^ ((-1:ℝ)/p)) M := by
    intro i j k hs
    obtain ⟨ha,hb,hc⟩ := h.folded i j k hs
    exact ⟨nonpos ha,nonpos hb,nonpos hc⟩
  exact tetrahedral_minimum hp ⟨powerLength p hp,jets_of_mixed h.regular mix,
    h.swap,h.cyclic,h.gradient,h.boundary,h.analytic,h.lower,h.deficit⟩ h.scale hm

end TetraBridge
