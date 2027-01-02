import EdgeForest
import EdgeAngle
import EdgeBridge
import EdgeSupport

open Real Set Filter Topology EdgeMoment
noncomputable section
namespace Edge

/-- A normalized positive expansion at order n ≥ 1. Subtract log 4
and the 2n log-odds tilt. A finite list encodes the nonzero packets. -/
structure Packets (n : ℕ) where
  size : ℕ
  a : Fin size → ℕ
  b : Fin size → ℕ
  w : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ w i
  cap : ∀ i, a i < 2*(n+1)
  pos : ∀ x : ℝ, 0 < x →
    0 < ∑ i, w i * exp (((a i:ℝ)-2*((n:ℝ)+1))*v x + (b i:ℝ)*x)

def Packets.cost {n : ℕ} (p : Packets n) (x : ℝ) :=
  ((n:ℝ)+1)⁻¹ * log (∑ i, p.w i * exp (((p.a i:ℝ)-2*((n:ℝ)+1))*v x +
      (p.b i:ℝ)*x)) - log 4

theorem Packets.convex {n : ℕ} (p : Packets n) : ConvexOn ℝ (Ioi 0) p.cost := by
  have hh := logsum Finset.univ p.w
    (fun i x => ((p.a i:ℝ)-2*((n:ℝ)+1))*v x + (p.b i:ℝ)*x)
    (fun i _ => p.nonneg i) (fun i _ => atom (by
      apply sub_nonpos.mpr
      exact_mod_cast (p.cap i).le)) p.pos
  have h := (hh.smul (by positivity : 0 ≤ ((n:ℝ)+1)⁻¹)).add_const (-log 4)
  simpa only [smul_eq_mul, sub_eq_add_neg, cost] using h

/-- In particular, the convexity used below is a theorem for every
pointwise limit of two-forest packets. -/
theorem packet_limit {Q : ℝ → ℝ} (p : ∀ n : ℕ, Packets n)
    (lim : ∀ x : ℝ, 0 < x → Tendsto (fun n => (p n).cost x) atTop (𝓝 (pressure Q x))) :
    ConvexOn ℝ (Ioi 0) (pressure Q) :=
  convex_limit (fun n => (p n).convex) lim

def rateAt (Q : ℝ → ℝ) (q t : ℝ) := Q t - 6 * D q t

/-- Relative error at the original temperature. All imported Ising
hypotheses are visible: no regular variation or limiting exponent. -/
theorem edge_recovery {Q : ℝ → ℝ} {q t a z θ r U e b : ℝ}
    (packs : ∀ n : ℕ, Packets n)
    (lim : ∀ x : ℝ, 0 < x → Tendsto (fun n => (packs n).cost x) atTop (𝓝 (pressure Q x)))
    (anti : AntitoneOn Q (Ioo 0 1))
    (hq : q ∈ Ioo (0:ℝ) 1) (hq' : 1/3 < q) (ht : t ∈ Ioo (0:ℝ) 1)
    (maximizes : ∀ s ∈ Ioo (0:ℝ) 1, rateAt Q q s ≤ rateAt Q q t)
    (ha : 0 < a) (haq : a ≤ (6*q-2)/2) (hz : 0 < z) (hqz : q ≤ 1-z)
    (hθ : 0 < θ) (hθ' : θ ≤ 1/2) (gap : Q q = -log (1-sin θ ^ 2))
    (hr : 1/15 < r) (hr1 : r ≤ 1/3) (hu : 0 ≤ U) (he : 0 < e)
    (hab : V q ≤ b) (hcut : b ≤ V q + width (sin θ ^ 2) r)
    (approx : ∀ n : ℕ, 2 ≤ n → ∃ f f' : ℝ → ℝ,
      Q q ≤ f (V q) ∧ f b ≤ Q (logistic (V q + width (sin θ ^ 2) r)) + 3 * log (32*n)/n ∧
      (∀ u ∈ Icc (V q) b, HasDerivWithinAt f (f' u) (Icc (V q) b) u) ∧
      (∀ u ∈ Ico (V q) b, Nonempty (Row (sin θ ^ 2) ((1+3*r)/2) U e n (f' u)))) :
    (∀ s ∈ Ioo (0:ℝ) 1, rateAt Q q t ≤ rateAt Q q s → s=t) ∧
    0 ≤ q-t ∧ q-t ≤ (3*speedConst r U e/z/(2*a))*(sin θ ^ 2)^((8:ℝ)/15) ∧
    a*(q-t)^2 ≤ rateAt Q q t - Q q ∧
    |rateAt Q q t/θ^2-1| ≤ ((3*speedConst r U e/z)^2/(4*a)+2)*θ^((2:ℝ)/15) := by
  have hc := packet_limit packs lim
  have hopt := optimizing Q hq ht maximizes
  obtain ⟨M,hm,h⟩ := choose_support hc hq anti
  have identity : gain (pressure Q) q t = rateAt Q q t - Q q :=
    gain_identity Q hq ht
  have low := hopt.separation hc hq' hq
  have hl : 0 ≤ gain (pressure Q) q t :=
    le_trans (mul_nonneg (by linarith : 0 ≤ (6*q-2)/2) (sq_nonneg _)) low
  have left := left_of_diag hq ht anti hl
  have hg : 0 < sin θ ^ 2 := by
    have e := Real.sin_gt_sub_cube hθ (by linarith)
    exact sq_pos_of_pos (by nlinarith [mul_le_mul_of_nonneg_right (show θ^2 ≤ 1 by nlinarith) hθ.le])
  have hg1 : sin θ ^ 2 ≤ 1 := Real.sin_sq_le_sq.trans (by nlinarith)
  obtain ⟨move,lo,hi⟩ := row_comparison hq hq' h hm hopt hc left ha haq hz hqz
    hg hg1 hr hr1 hu he hab hcut approx
  rw [identity] at lo hl hi
  refine ⟨?_, sub_nonneg.mpr left, move, lo, ?_⟩
  · intro s hs heq
    have hu := optimizing Q hq hs (fun j hj => (maximizes j hj).trans heq)
    exact hu.unique hopt hc hq'
  · rw [gap] at hl hi
    exact relative hθ hθ' (by positivity) hl hi
end Edge
