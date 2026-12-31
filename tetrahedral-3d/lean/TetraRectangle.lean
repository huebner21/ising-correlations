import TetraBridge
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Two ordinary mean value theorems identify the outermost limit in
TetraBridge.Recovered. The third coordinate may vary with the rectangle. -/

namespace TetraRectangle
open Set Filter Topology TetraShape

/-- Forward mixed difference, with a sign opposite to the folded observable. -/
def delta (f : Shape) (a b c d z : ℝ) : ℝ :=
  (f b d z - f b c z) - (f a d z - f a c z)

/-- The first variable runs from a to b, the second from c to d.
Only ordinary one-variable derivatives on the respective lines are required. -/
theorem mean_value (f F G : Shape) {a b c d z : ℝ}
    (hab : a < b) (hcd : c < d)
    (hx : ∀ s ∈ Icc a b, ∀ t ∈ Icc c d,
      HasDerivAt (fun u => f u t z) (F s t z) s)
    (hy : ∀ s ∈ Ioo a b, ∀ t ∈ Icc c d,
      HasDerivAt (fun v => F s v z) (G s t z) t) :
    ∃ s ∈ Ioo a b, ∃ t ∈ Ioo c d, G s t z = delta f a b c d z / ((b-a)*(d-c)) := by
  have hd (s) (hs : s ∈ Icc a b) :
      HasDerivAt (fun u => f u d z - f u c z) (F s d z - F s c z) s :=
    (hx s hs d (right_mem_Icc.mpr hcd.le)).sub (hx s hs c (left_mem_Icc.mpr hcd.le))
  obtain ⟨s,hs,eqx⟩ := exists_hasDerivAt_eq_slope
    (fun u => f u d z - f u c z) (fun u => F u d z - F u c z) hab
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
  obtain ⟨t,ht,eqy⟩ := exists_hasDerivAt_eq_slope
    (fun v => F s v z) (fun v => G s v z) hcd
    (fun v hv => (hy s hs v hv).continuousAt.continuousWithinAt)
    (fun v hv => hy s hs v (Ioo_subset_Icc_self hv))
  refine ⟨s,hs,t,ht,?_⟩
  unfold delta
  rw [eqy,eqx,div_div]

/-- Indexing starts after restricting to a sufficiently small neighborhood. -/
structure Family (f F G : Shape) (x y z : ℝ) where
  a : ℕ → ℝ
  b : ℕ → ℝ
  c : ℕ → ℝ
  d : ℕ → ℝ
  w : ℕ → ℝ
  ltX : ∀ n, a n < b n
  ltY : ∀ n, c n < d n
  ha : Tendsto a atTop (𝓝 x)
  hb : Tendsto b atTop (𝓝 x)
  hc : Tendsto c atTop (𝓝 y)
  hd : Tendsto d atTop (𝓝 y)
  hw : Tendsto w atTop (𝓝 z)
  dx : ∀ n, ∀ s ∈ Icc (a n) (b n), ∀ t ∈ Icc (c n) (d n),
    HasDerivAt (fun u => f u t (w n)) (F s t (w n)) s
  dy : ∀ n, ∀ s ∈ Ioo (a n) (b n), ∀ t ∈ Icc (c n) (d n),
    HasDerivAt (fun v => F s v (w n)) (G s t (w n)) t
  cont : ContinuousAt (fun p : ℝ × ℝ × ℝ => G p.1 p.2.1 p.2.2) (x,y,z)

variable {f F G : Shape} {x y z : ℝ}

def diff (r : Family f F G x y z) (n : ℕ) : ℝ :=
  delta f (r.a n) (r.b n) (r.c n) (r.d n) (r.w n)

theorem rectangle_limit (r : Family f F G x y z) :
    Tendsto (fun n => diff r n / ((r.b n-r.a n)*(r.d n-r.c n))) atTop (𝓝 (G x y z)) := by
  choose s hs t ht he using fun n =>
    mean_value f F G (r.ltX n) (r.ltY n) (r.dx n) (r.dy n)
  have ss : Tendsto s atTop (𝓝 x) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    r.ha r.hb (fun n => (hs n).1.le) (fun n => (hs n).2.le)
  have tt : Tendsto t atTop (𝓝 y) := tendsto_of_tendsto_of_tendsto_of_le_of_le
    r.hc r.hd (fun n => (ht n).1.le) (fun n => (ht n).2.le)
  have hh : Tendsto (fun n => G (s n) (t n) (r.w n)) atTop (𝓝 (G x y z)) :=
    r.cont.tendsto.comp (ss.prodMk_nhds (tt.prodMk_nhds r.hw))
  have hfn : (fun n => G (s n) (t n) (r.w n)) =
      (fun n => diff r n / ((r.b n-r.a n)*(r.d n-r.c n))) := funext he
  rwa [hfn] at hh

/-- With the three inner-limit identifications, the mixed derivative is
recovered without assuming any convergence of a difference quotient. -/
theorem recovered (r : Family f F G x y z)
    (sample : ℕ → ℕ → ℕ → ℕ → TetraFold.Experiment)
    (vol : ℕ → ℕ → ℕ → ℝ) (scaled : ℕ → ℕ → ℝ)
    (hvol : ∀ k b n, Tendsto (fun v => (sample k b n v).value) atTop (𝓝 (vol k b n)))
    (hscale : ∀ k b, Tendsto (vol k b) atTop (𝓝 (scaled k b)))
    (hpoint : ∀ k, Tendsto (scaled k) atTop (𝓝 (-diff r k / 4))) :
    TetraBridge.Recovered (G x y z) :=
  ⟨sample, vol, scaled, diff r, (fun n => r.b n-r.a n), (fun n => r.d n-r.c n),
    hvol, hscale, hpoint, (fun n => sub_pos.mpr (r.ltX n)),
    (fun n => sub_pos.mpr (r.ltY n)), rectangle_limit r⟩

end TetraRectangle
