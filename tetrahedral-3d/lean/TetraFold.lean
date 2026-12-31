import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pi

/-! Two-mirror Ising positivity for a finite set of folded sites.
The local coordinates are four times the normalized projections. Each mirror
deletes a direction by repeating signs. Unused bits only multiply partition
sums by a common constant. -/

namespace TetraFold

abbrev Quad := Bool × Bool × Bool × Bool
abbrev Mask := Bool × Bool
abbrev Turn := Bool × Bool × Bool
abbrev Channel := Bool × Bool

def sign (x : Bool) : ℤ := if x then -1 else 1

/-- A true mask entry means that this coordinate lies on the mirror. -/
def masked (m : Mask) (q : Quad) : ℤ × ℤ × ℤ × ℤ :=
  let (a,b,c,d) := q
  (sign a, sign (if m.1 then a else b), sign (if m.2 then a else c),
   sign (if m.1 then (if m.2 then a else c) else (if m.2 then b else d)))

/-- The order of the four characters is 1, i, j, -ij. -/
def walsh (q : ℤ × ℤ × ℤ × ℤ) (k : Channel) : ℤ :=
  let (a,b,c,d) := q
  match k with
  | (false,false) => a+b+c+d
  | (true,false) => a-b+c-d
  | (false,true) => a+b-c-d
  | (true,true) => -a+b+c-d

def act (m : Mask) (t : Turn) (q : Quad) : Quad :=
  let (s,x,y) := t
  let (a,b,c,d) := q
  let (a,b,c,d) := if x && !m.1 then (b,a,d,c) else (a,b,c,d)
  let (a,b,c,d) := if y && !m.2 then (c,d,a,b) else (a,b,c,d)
  if s then (!a,!b,!c,!d) else (a,b,c,d)

def factor (t : Turn) (k : Channel) : ℤ :=
  sign t.1 * (if k.1 then sign t.2.1 else 1) * (if k.2 then sign t.2.2 else 1)

set_option maxHeartbeats 6000000 in
theorem invol : ∀ (m : Mask) (t : Turn) (q : Quad), act m t (act m t q) = q := by
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem transform : ∀ (m : Mask) (t : Turn) (q : Quad) (k : Channel),
    walsh (masked m (act m t q)) k = factor t k * walsh (masked m q) k := by
  decide +kernel

set_option maxHeartbeats 6000000 in
theorem straighten : ∀ (m : Mask) (q : Quad), ∃ (t : Turn), ∀ k : Channel,
    walsh (masked m q) k = factor t k * |walsh (masked m q) k| := by
  decide +kernel
variable {ι : Type*}

abbrev Mark (ι : Type*) := ι × Channel
abbrev Config (ι : Type*) := ι → Quad

noncomputable def phi (m : ι → Mask) (x : Config ι) (i : Mark ι) : ℝ :=
  (walsh (masked (m i.1) (x i.1)) i.2 : ℝ) / 4

noncomputable def mono (m : ι → Mask) (x : Config ι) (l : List (Mark ι)) : ℝ :=
  (l.map (phi m x)).prod

def turnPerm (m : ι → Mask) (u : ι → Turn) : Equiv.Perm (Config ι) :=
  Function.Involutive.toPerm (fun x i => act (m i) (u i) (x i))
    (fun x => funext (fun i => invol (m i) (u i) (x i)))

noncomputable def multiplier (u : ι → Turn) (l : List (Mark ι)) : ℝ :=
  (l.map (fun i => (factor (u i.1) i.2 : ℝ))).prod

theorem mono_turn (m : ι → Mask) (u : ι → Turn) (l : List (Mark ι)) (x : Config ι) :
    mono m (turnPerm m u x) l = multiplier u l * mono m x l := by
  induction l with
  | nil => simp [mono, multiplier]
  | cons i l ih =>
    have h : phi m (turnPerm m u x) i = (factor (u i.1) i.2 : ℝ) * phi m x i := by
      unfold phi
      change ((walsh (masked _ (act (m i.1) (u i.1) (x i.1))) i.2 : ℤ) : ℝ) / 4 = _
      rw [transform, Int.cast_mul]
      ring
    simp only [mono, multiplier, List.map_cons, List.prod_cons] at ih ⊢
    rw [h, ih]
    ring

variable [Fintype ι] [DecidableEq ι]

theorem uniform_nonneg (m : ι → Mask) (l : List (Mark ι)) :
    0 ≤ ∑ x : Config ι, mono m x l := by
  by_cases h : ∀ x : Config ι, 0 ≤ mono m x l
  · exact Finset.sum_nonneg fun x _ => h x
  push Not at h
  obtain ⟨x,hx⟩ := h
  have a : ∀ i : ι, ∃ t : Turn, ∀ k : Channel,
      walsh (masked (m i) (x i)) k = factor t k * |walsh (masked (m i) (x i)) k| :=
    fun i => straighten (m i) (x i)
  choose u hu using a
  have hp : mono m x l = multiplier u l * (l.map fun i => |phi m x i|).prod := by
    unfold mono multiplier
    rw [← List.prod_map_mul]
    congr 1
    apply List.map_congr_left
    intro i _
    unfold phi
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4), ← Int.cast_abs, ← mul_div_assoc, ← Int.cast_mul, ← hu]
  have hn : multiplier u l < 0 := by
    by_contra! h0
    rw [hp] at hx
    apply (not_lt_of_ge (mul_nonneg h0 (List.prod_nonneg ?_))) hx
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact abs_nonneg _
  have he := Equiv.sum_comp (turnPerm m u) (fun y => mono m y l)
  simp only [mono_turn, ← Finset.mul_sum] at he
  exact le_of_eq (by
    have hz : (multiplier u l - 1) * (∑ y : Config ι, mono m y l) = 0 := by
      rw [sub_mul, one_mul, he, sub_self]
    exact ((mul_eq_zero.mp hz).resolve_left (by linarith)).symm)

def Good (m : ι → Mask) (W : Config ι → ℝ) : Prop :=
  ∀ l, 0 ≤ ∑ x, W x * mono m x l

def Preserves (m : ι → Mask) (F : Config ι → ℝ) : Prop :=
  ∀ W, Good m W → Good m (fun x => F x * W x)

variable {m : ι → Mask} {F G : Config ι → ℝ}

theorem preserves_const {a : ℝ} (ha : 0 ≤ a) : Preserves m (fun _ => a) := by
  intro W hW l
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_nonneg ha (hW l)

theorem preserves_coord (i : Mark ι) : Preserves m (fun x => phi m x i) := by
  intro W hW l
  apply le_of_le_of_eq (hW (i :: l))
  apply Finset.sum_congr rfl
  intro x _
  simp only [mono, List.map_cons, List.prod_cons]
  ring

theorem Preserves.mul (hF : Preserves m F) (hG : Preserves m G) :
    Preserves m (fun x => F x * G x) := by
  intro W hW
  simp only [mul_assoc]
  exact hF _ (hG W hW)

theorem Preserves.add (hF : Preserves m F) (hG : Preserves m G) :
    Preserves m (fun x => F x + G x) := by
  intro W hW l
  simp only [add_mul, Finset.sum_add_distrib]
  exact add_nonneg (hF W hW l) (hG W hW l)

theorem Preserves.pow (hF : Preserves m F) (n : ℕ) :
    Preserves m (fun x => F x ^ n) := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact preserves_const zero_le_one
  | succ n ih =>
    simp only [pow_succ]
    exact ih.mul hF
theorem Preserves.exp (hF : Preserves m F) :
    Preserves m (fun x => Real.exp (F x)) := by
  intro W hW l
  have hh (x : Config ι) : HasSum
      (fun n : ℕ => F x ^ n / n.factorial * W x * mono m x l)
      (Real.exp (F x) * W x * mono m x l) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact ((NormedSpace.expSeries_div_summable (F x)).hasSum.mul_right _).mul_right _
  have g : HasSum (fun n : ℕ => ∑ x, F x ^ n / n.factorial * W x * mono m x l)
      (∑ x, Real.exp (F x) * W x * mono m x l) :=
    hasSum_sum (f := fun x (n : ℕ) => F x ^ n / n.factorial * W x * mono m x l)
      (fun x _ => hh x)
  apply HasSum.nonneg _ g
  intro n
  have hpos : (0 : ℝ) ≤ (n.factorial : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  simp only [div_eq_mul_inv]
  exact ((hF.pow n).mul (preserves_const hpos)) W hW l
abbrev A : Channel := (false,false)
abbrev B : Channel := (true,false)
abbrev C : Channel := (false,true)
abbrev D : Channel := (true,true)

noncomputable def spin (m : ι → Mask) (x : Config ι) (i : ι) (k : Channel) : ℝ :=
  let (a,b,c,d) := masked (m i) (x i)
  match k with
  | (false,false) => (a : ℝ)
  | (true,false) => (b : ℝ)
  | (false,true) => (c : ℝ)
  | (true,true) => (d : ℝ)

/-- The coefficient of this average is the physical bond coupling times orbit size.
Repeating a bond due to a stabilizer cancels out in the average. -/
noncomputable def orbit (m : ι → Mask) (x : Config ι) (i j : ι) : ℝ :=
  (spin m x i A * spin m x j A + spin m x i B * spin m x j B +
   spin m x i C * spin m x j C + spin m x i D * spin m x j D) / 4

omit [Fintype ι] [DecidableEq ι] in
theorem parseval (m : ι → Mask) (x : Config ι) (i j : ι) :
    orbit m x i j =
      phi m x (i,A) * phi m x (j,A) + phi m x (i,B) * phi m x (j,B) +
      phi m x (i,C) * phi m x (j,C) + phi m x (i,D) * phi m x (j,D) := by
  simp only [orbit, spin, phi, walsh, Int.cast_add, Int.cast_sub, Int.cast_neg]
  ring

abbrev Bond (ι : Type*) := ι × ι × ℝ

noncomputable def energy (m : ι → Mask) (edges : List (Bond ι)) (x : Config ι) : ℝ :=
  (edges.map fun e => e.2.2 * orbit m x e.1 e.2.1).sum

theorem preserves_energy (m : ι → Mask) (edges : List (Bond ι))
    (ferro : ∀ e ∈ edges, 0 ≤ e.2.2) : Preserves m (energy m edges) := by
  induction edges with
  | nil =>
    simpa [energy] using (preserves_const (m := m) (le_refl (0 : ℝ)))
  | cons e l ih =>
    have h₀ : 0 ≤ e.2.2 := ferro e List.mem_cons_self
    have h₁ := ih fun f hf => ferro f (List.mem_cons_of_mem e hf)
    have h₂ (c : Channel) : Preserves m
        (fun x => phi m x (e.1,c) * phi m x (e.2.1,c)) :=
      (preserves_coord _).mul (preserves_coord _)
    have h₃ : Preserves m (fun x => orbit m x e.1 e.2.1) := by
      simp only [parseval]
      exact (((h₂ A).add (h₂ B)).add (h₂ C)).add (h₂ D)
    exact ((preserves_const h₀).mul h₃).add h₁

/-- Finite-volume Gibbs numerator for every list of folded marks. -/
theorem gibbs (m : ι → Mask) (edges : List (Bond ι))
    (ferro : ∀ e ∈ edges, 0 ≤ e.2.2) (l : List (Mark ι)) :
    0 ≤ ∑ x, Real.exp (energy m edges x) * mono m x l := by
  have u : Good m (fun _ => 1) := fun j => by simpa using uniform_nonneg m j
  simpa only [mul_one] using (preserves_energy m edges ferro).exp _ u l

theorem expectation (m : ι → Mask) (edges : List (Bond ι))
    (ferro : ∀ e ∈ edges, 0 ≤ e.2.2) (l : List (Mark ι)) :
    0 ≤ (∑ x, Real.exp (energy m edges x) * mono m x l) /
          (∑ x, Real.exp (energy m edges x)) :=
  div_nonneg (gibbs m edges ferro l)
    (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)

omit [Fintype ι] [DecidableEq ι] in
/-- Simultaneous reflections preserve every bond interaction. -/
theorem simultaneous (m : ι → Mask) (x : Config ι) (i : ι) (k : Channel)
    (t : Turn) : phi m (turnPerm m (fun _ => t) x) (i,k) =
    (factor t k : ℝ) * phi m x (i,k) := by
  simpa only [mono, multiplier, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    mul_one] using mono_turn m (fun _ => t) [(i,k)] x

omit [Fintype ι] [DecidableEq ι] in
theorem same_energy (m : ι → Mask) (edges : List (Bond ι)) (x : Config ι) (t : Turn) :
    energy m edges (turnPerm m (fun _ => t) x) = energy m edges x := by
  have pair (i j : ι) (k : Channel) :
      phi m (turnPerm m (fun _ => t) x) (i,k) * phi m (turnPerm m (fun _ => t) x) (j,k) =
      phi m x (i,k) * phi m x (j,k) := by
    have hh : ∀ a : Turn, ∀ b : Channel, factor a b * factor a b = 1 := by decide +kernel
    rw [simultaneous, simultaneous, mul_mul_mul_comm, ← Int.cast_mul, hh, Int.cast_one, one_mul]
  simp only [energy, parseval, pair]

theorem vanish (m : ι → Mask) (edges : List (Bond ι)) (l : List (Mark ι)) (t : Turn)
    (h : multiplier (fun _ => t) l = -1) :
    (∑ x, Real.exp (energy m edges x) * mono m x l) = 0 := by
  have he := Equiv.sum_comp (turnPerm m (fun _ => t))
    (fun x => Real.exp (energy m edges x) * mono m x l)
  simp only [same_energy, mono_turn, h, neg_one_mul, mul_neg, Finset.sum_neg_distrib] at he
  linarith

omit [Fintype ι] [DecidableEq ι] in
theorem spin_decompose (m : ι → Mask) (x : Config ι) (i : ι) :
    spin m x i A = phi m x (i,A) + phi m x (i,B) + phi m x (i,C) - phi m x (i,D) := by
  simp only [spin, phi, walsh, Int.cast_add, Int.cast_sub, Int.cast_neg]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem on_common_axis (m : ι → Mask) (x : Config ι) (i : ι) (h : m i = (true,true)) :
    spin m x i A = phi m x (i,A) := by
  simp [spin, phi, walsh, masked, h]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem on_second_mirror (m : ι → Mask) (x : Config ι) (i : ι) (h : (m i).2 = true) :
    spin m x i A - spin m x i B = 2 * phi m x (i,B) := by
  simp [spin, phi, walsh, masked, h]
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem on_first_mirror (m : ι → Mask) (x : Config ι) (i : ι) (h : (m i).1 = true) :
    spin m x i A - spin m x i C = 2 * phi m x (i,C) := by
  simp [spin, phi, walsh, masked, h]
  ring
/-- The four real spin correlations at the corners of the rectangle.
The first mark is on both mirrors, the second is on the second mirror and
the third is on the first. The fourth remains at the positive representative. -/
noncomputable def corner (m : ι → Mask) (edges : List (Bond ι)) (a b c d : ι)
    (k l : Channel) : ℝ :=
  (∑ x, Real.exp (energy m edges x) *
    (spin m x a A * spin m x b k * spin m x c l * spin m x d A)) /
  (∑ x, Real.exp (energy m edges x))

theorem mixed (m : ι → Mask) (edges : List (Bond ι)) (ferro : ∀ e ∈ edges, 0 ≤ e.2.2)
    (a b c d : ι) (ha : m a = (true,true)) (hb : (m b).2 = true)
    (hc : (m c).1 = true) :
    corner m edges a b c d A A + corner m edges a b c d B C ≤
    corner m edges a b c d A C + corner m edges a b c d B A := by
  let L : Channel → List (Mark ι) := fun j => [(a,A),(b,B),(c,C),(d,j)]
  let f : Channel → Config ι → ℝ := fun j x => Real.exp (energy m edges x) * mono m x (L j)
  have fA : (∑ x, f A x) = 0 := by
    apply vanish m edges (L A) (false,true,false)
    norm_num [multiplier, L, A, B, C, factor, sign]
  have fB : (∑ x, f B x) = 0 := by
    apply vanish m edges (L B) (false,false,true)
    norm_num [multiplier, L, A, B, C, factor, sign]
  have fC : (∑ x, f C x) = 0 := by
    apply vanish m edges (L C) (false,true,false)
    norm_num [multiplier, L, A, B, C, factor, sign]
  have fD : 0 ≤ ∑ x, f D x := gibbs m edges ferro _
  have g : (∑ x, Real.exp (energy m edges x) *
      (spin m x a A * (spin m x b A - spin m x b B) *
       (spin m x c A - spin m x c C) * spin m x d A)) =
      4 * ((∑ x, f A x) + (∑ x, f B x) + (∑ x, f C x) - (∑ x, f D x)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [on_common_axis m x a ha, on_second_mirror m x b hb, on_first_mirror m x c hc,
      spin_decompose m x d]
    simp only [f, L, mono, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    ring
  rw [fA, fB, fC] at g
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib] at g
  unfold corner
  rw [← add_div, ← add_div]
  apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  linarith only [g, fD]

/-- A linear combination of folded coordinates with nonnegative coefficients. -/
noncomputable def packet (m : ι → Mask) (p : List (ℝ × Mark ι)) (x : Config ι) : ℝ :=
  (p.map fun i => i.1 * phi m x i.2).sum

theorem preserves_packet (m : ι → Mask) (p : List (ℝ × Mark ι))
    (h : ∀ i ∈ p, 0 ≤ i.1) : Preserves m (packet m p) := by
  induction p with
  | nil => simpa [packet] using (preserves_const (m := m) (le_refl (0 : ℝ)))
  | cons i l ih =>
    have h₀ : 0 ≤ i.1 := h i List.mem_cons_self
    have h₁ := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    exact ((preserves_const h₀).mul (preserves_coord i.2)).add h₁

/-- An arbitrary product of nonnegatively smeared channels. -/
theorem smeared (m : ι → Mask) (edges : List (Bond ι)) (ferro : ∀ e ∈ edges, 0 ≤ e.2.2)
    (ps : List (List (ℝ × Mark ι))) (pos : ∀ p ∈ ps, ∀ i ∈ p, 0 ≤ i.1) :
    0 ≤ (∑ x, Real.exp (energy m edges x) * (ps.map (fun p => packet m p x)).prod) /
          (∑ x, Real.exp (energy m edges x)) := by
  have hp : Preserves m (fun x => (ps.map (fun p => packet m p x)).prod) := by
    induction ps with
    | nil => simpa using (preserves_const (m := m) (zero_le_one' ℝ))
    | cons p l ih =>
      have h := ih (fun q hq => pos q (List.mem_cons_of_mem _ hq))
      exact (preserves_packet m p (pos p List.mem_cons_self)).mul h
  have u : Good m (fun _ => 1) := fun j => by simpa using uniform_nonneg m j
  have h := ((preserves_energy m edges ferro).exp.mul hp) _ u []
  apply div_nonneg _ (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
  simpa only [mono, List.map_nil, List.prod_nil, mul_one] using h

/-- Finite data for a nonnegatively smeared experiment. The underlying site
type can vary freely between scales. -/
structure Experiment where
  size : ℕ
  mask : Fin size → Mask
  edges : List (Bond (Fin size))
  ferro : ∀ e ∈ edges, 0 ≤ e.2.2
  marks : List (List (ℝ × Mark (Fin size)))
  nonneg : ∀ p ∈ marks, ∀ i ∈ p, 0 ≤ i.1

noncomputable def Experiment.value (e : Experiment) : ℝ :=
  (∑ x, Real.exp (energy e.mask e.edges x) *
    (e.marks.map (fun p => packet e.mask p x)).prod) /
  (∑ x, Real.exp (energy e.mask e.edges x))

open Filter Topology

/-- Sign transfer. The three inner limits are taken successively in the order
volume, scaling, smoothing. The outer limit identifies the mixed derivative.
Existence and identification of those limits are hypotheses. -/
theorem mixed_limit
    (sample : ℕ → ℕ → ℕ → ℕ → Experiment)
    (vol : ℕ → ℕ → ℕ → ℝ) (scaled : ℕ → ℕ → ℝ) (delta dx dy : ℕ → ℝ) (hess : ℝ)
    (hvol : ∀ k b n, Tendsto (fun v => (sample k b n v).value) atTop (𝓝 (vol k b n)))
    (hscale : ∀ k b, Tendsto (vol k b) atTop (𝓝 (scaled k b)))
    (hpoint : ∀ k, Tendsto (scaled k) atTop (𝓝 (-delta k / 4)))
    (hx : ∀ k, 0 < dx k) (hy : ∀ k, 0 < dy k)
    (hdiff : Tendsto (fun k => delta k / (dx k * dy k)) atTop (𝓝 hess)) :
    hess ≤ 0 := by
  have pos (s : Experiment) : 0 ≤ s.value := smeared _ _ s.ferro _ s.nonneg
  have pvol (k b n : ℕ) : 0 ≤ vol k b n :=
    ge_of_tendsto (hvol k b n) (Eventually.of_forall fun v => pos (sample k b n v))
  have pscale (k b : ℕ) : 0 ≤ scaled k b :=
    ge_of_tendsto (hscale k b) (Eventually.of_forall (pvol k b))
  have pdelta (k : ℕ) : delta k ≤ 0 := by
    have := ge_of_tendsto (hpoint k) (Eventually.of_forall (pscale k))
    linarith
  exact le_of_tendsto hdiff (Eventually.of_forall fun k =>
    div_nonpos_of_nonpos_of_nonneg (pdelta k) (mul_pos (hx k) (hy k)).le)

end TetraFold
