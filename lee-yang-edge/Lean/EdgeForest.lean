import EdgeGeometry
open Real Set Filter Topology
noncomputable section
namespace Edge

/-- A packet before u substitution, of order n, is p^a t^j (1+t)^l. -/
def Allowed (n a j l : ℕ) :=
  n ≤ a ∧ a+j+l ≤ 6*n ∧ (n = 0 ∨ a < 2*n)

theorem product {n m a b j k l r : ℕ} (h : Allowed n a j l) (g : Allowed m b k r) :
    Allowed (n+m) (a+b) (j+k) (l+r) := by
  unfold Allowed at *
  omega

/-- One missing-edge component. f counts accepted equality edges, b counts
boundary edges, e internal edges, and l the accepted edges of weight two. -/
theorem component {k f e b j l : ℕ} (hk : 0 < k) (hf : f < k)
    (degree : 2*e+b+1 ≤ 6*k) (cost : (k-1)+f+j+l ≤ 2*e+b) :
    Allowed k (k+f) j l := by
  unfold Allowed
  omega

theorem binomial {n a j l i : ℕ} (h : Allowed n a j l) (hn : 0 < n) (hi : i ≤ l) :
    n ≤ a ∧ a ≤ 2*n-1 ∧ a+(6*n-a-j-l+i) ≤ 6*n := by
  unfold Allowed at h
  omega

theorem optional_identity (p : ℝ) :
    1-(1-p)^2=p*(1+(1-p)) ∧ (1-p)^2 + p*(1+(1-p))=1 := by
  constructor <;> ring

/-- Convexity of log of a positive finite sum of exponentials, proved using
the elementary entropy inequality at the interpolating point. -/
theorem logsum {ι : Type*} (s : Finset ι) (w : ι → ℝ) (f : ι → ℝ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hf : ∀ i ∈ s, ConvexOn ℝ (Ioi 0) (f i))
    (hpos : ∀ x : ℝ, 0 < x → 0 < ∑ i ∈ s, w i * exp (f i x)) :
    ConvexOn ℝ (Ioi 0) (fun x => log (∑ i ∈ s, w i * exp (f i x))) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ Ioi (0:ℝ) := convex_Ioi _ hx hy ha hb hab
  let S (x : ℝ) := ∑ i ∈ s, w i * exp (f i x)
  let d (i : ι) (t : ℝ) := f i t - log (S t)
  have he : ∀ t : ℝ, 0 < t → (∑ i ∈ s, w i * exp (d i t)) = 1 := by
    intro t ht
    have ep : 0 < S t := hpos _ ht
    simp only [d, exp_sub, exp_log ep, ← mul_assoc, div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ ep.ne'
  have aux : ∀ i ∈ s, ∀ t : ℝ,
      w i * exp (d i z) * (d i t - d i z) ≤ w i * exp (d i t) - w i * exp (d i z) := by
    intro i hi t
    have p := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d i t-d i z))
      (show 0 ≤ w i * exp (d i z) from mul_nonneg (hw i hi) (exp_pos _).le)
    rw [mul_assoc _ _ (exp _), ← exp_add, add_sub_cancel] at p
    linarith
  have h : ∀ i ∈ s, w i * exp (d i z) * (log (S z) - a * log (S x) - b * log (S y)) ≤
      a*(w i*exp (d i x)-w i*exp (d i z)) + b*(w i*exp (d i y)-w i*exp (d i z)) := by
    intro i hi
    have u := (hf i hi).2 hx hy ha hb hab
    change f i z ≤ a * f i x + b * f i y at u
    have hr : log (S z) - a*log (S x)-b*log (S y) ≤
        a*(d i x-d i z)+b*(d i y-d i z) := by
      unfold d
      linarith [congrArg (· * f i z) hab, congrArg (· * log (S z)) hab]
    linarith only [mul_le_mul_of_nonneg_left (aux i hi x) ha,
      mul_le_mul_of_nonneg_left (aux i hi y) hb,
      mul_le_mul_of_nonneg_left hr (mul_nonneg (hw i hi) (exp_pos (d i z)).le)]
  have g := Finset.sum_le_sum h
  simp only [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_sub_distrib, he _ hx, he _ hy, he _ hz] at g
  change log (S z) ≤ a*log (S x) + b*log (S y)
  linarith

theorem atom {a b : ℝ} (ha : a ≤ 0) :
    ConvexOn ℝ (Ioi 0) (fun x => a*v x + b*x) := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy c d h₁ h₂ h₃
  have l := mul_le_mul_of_nonpos_left (concave_v.2 hx hy h₁ h₂ h₃) ha
  simp only [smul_eq_mul] at *
  linarith

/-- The orderwise exponents come from the positive two-forest expansion.
The convergence premise is pointwise, with no derivative convergence. -/
theorem convex_limit {F : ℝ → ℝ} {g : ℕ → ℝ → ℝ}
    (conv : ∀ n : ℕ, ConvexOn ℝ (Ioi 0) (g n))
    (lim : ∀ x : ℝ, 0 < x → Tendsto (fun n => g n x) atTop (𝓝 (F x))) :
    ConvexOn ℝ (Ioi 0) F := by
  refine ⟨convex_Ioi _,?_⟩
  intro x hx y hy a b ha hb h
  have hz : a • x + b • y ∈ Ioi (0:ℝ) := convex_Ioi _ hx hy ha hb h
  apply le_of_tendsto_of_tendsto (lim _ hz) (((lim _ hx).const_mul a).add ((lim _ hy).const_mul b))
  exact Eventually.of_forall (fun n => (conv n).2 hx hy ha hb h)
end Edge
