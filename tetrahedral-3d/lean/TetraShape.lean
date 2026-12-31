import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Symmetric degree-one shape functions in three coordinates.
The differential input is written out in scalar coordinates, on affine lines.
The intended length transformation is L(x) = x^(-1/p) for p > 0.
-/
open Set Filter Topology
namespace TetraShape

abbrev Shape := ℝ → ℝ → ℝ → ℝ

def line (f : Shape) (x y z u v w t : ℝ) : ℝ :=
  f (x+t*u) (y+t*v) (z+t*w)

def axis (f : Shape) : ℝ → ℝ := line f 1 1 1 2 (-1) (-1)

@[simp] theorem axis_val (f : Shape) (t : ℝ) :
    axis f t = f (1+2*t) (1-t) (1-t) := by
  unfold axis line
  ring_nf

/-- Only three independent off-diagonal entries are needed by symmetry of the Hessian. -/
theorem hessian_nonneg {x y z a b c d e g : ℝ} (u v w : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hd : d ≤ 0) (he : e ≤ 0) (hg : g ≤ 0)
    (ha : a*x + d*y + e*z = 0)
    (hb : d*x + b*y + g*z = 0)
    (hc : e*x + g*y + c*z = 0) :
    0 ≤ a*u^2 + b*v^2 + c*w^2 + 2*d*u*v + 2*e*u*w + 2*g*v*w := by
  have ha' : a = (-d*y-e*z)/x := (eq_div_iff hx.ne').mpr (by linarith)
  have hb' : b = (-d*x-g*z)/y := (eq_div_iff hy.ne').mpr (by linarith)
  have hc' : c = (-e*x-g*y)/z := (eq_div_iff hz.ne').mpr (by linarith)
  have edge (i j k l s : ℝ) (hi : 0 < i) (hj : 0 < j) (hs : s ≤ 0) :
      0 ≤ (-s*j/i)*k^2 + (-s*i/j)*l^2 + 2*s*k*l := by
    have eq : (-s*j/i)*k^2 + (-s*i/j)*l^2 + 2*s*k*l =
        (-s) * (j*k - i*l)^2 / (i*j) := by field_simp; ring
    rw [eq]
    exact div_nonneg (mul_nonneg (neg_nonneg.mpr hs) (sq_nonneg _)) (mul_pos hi hj).le
  rw [ha',hb',hc',sub_div,sub_div,sub_div]
  have ed := edge x y u v d hx hy hd
  have ee := edge x z u w e hx hz he
  have eg := edge y z v w g hy hz hg
  simp only [neg_mul,neg_div] at ed ee eg ⊢
  linarith only [ed,ee,eg]

/-- Three positive lengths corresponding to a nondegenerate triangle. -/
def Strict (L : ℝ → ℝ) (x y z : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ L x < L y + L z ∧ L y < L x + L z ∧ L z < L x + L y

/-- Closed normalized chamber, sorted by decreasing pair product. -/
def Ordered (L : ℝ → ℝ) (x y z : ℝ) : Prop :=
  0 < z ∧ z ≤ y ∧ y ≤ x ∧ x+y+z = 3 ∧ L z ≤ L x + L y

structure Length (L : ℝ → ℝ) : Prop where
  pos : ∀ t : ℝ, 0 < t → 0 < L t
  anti : StrictAntiOn L (Ioi 0)

theorem powerLength (p : ℝ) (hp : 0 < p) : Length (fun t : ℝ => t ^ ((-1 : ℝ)/p)) where
  pos _ ht := Real.rpow_pos_of_pos ht _
  anti _ hx _ _ hxy := Real.rpow_lt_rpow_of_neg hx hxy (div_neg_of_neg_of_pos (by norm_num) hp)

/-- The three row equations are Euler's differentiated identity.
The final equation is the second-order chain rule on the affine line.
No positivity of the diagonal entries or convexity is assumed. -/
def Jets (L : ℝ → ℝ) (f : Shape) : Prop :=
  ∀ x y z u v w t : ℝ, Strict L (x+t*u) (y+t*v) (z+t*w) →
    DifferentiableAt ℝ (line f x y z u v w) t ∧
    DifferentiableAt ℝ (deriv (line f x y z u v w)) t ∧
    ∃ a b c d e g : ℝ, d ≤ 0 ∧ e ≤ 0 ∧ g ≤ 0 ∧
    a*(x+t*u) + d*(y+t*v) + e*(z+t*w) = 0 ∧
    d*(x+t*u) + b*(y+t*v) + g*(z+t*w) = 0 ∧
    e*(x+t*u) + g*(y+t*v) + c*(z+t*w) = 0 ∧
    deriv (deriv (line f x y z u v w)) t =
      a*u^2 + b*v^2 + c*w^2 + 2*d*u*v + 2*e*u*w + 2*g*v*w

variable {L : ℝ → ℝ} {f : Shape}

theorem convexLine (h : Jets L f) {x y z u v w s : ℝ}
    (hc : ContinuousOn (line f x y z u v w) (Icc 0 s))
    (hseg : ∀ t ∈ Ioo (0 : ℝ) s, Strict L (x+t*u) (y+t*v) (z+t*w)) :
    ConvexOn ℝ (Icc 0 s) (line f x y z u v w) := by
  apply convexOn_of_deriv2_nonneg (convex_Icc 0 s) hc
  · rw [interior_Icc]
    intro t ht
    exact (h x y z u v w t (hseg t ht)).1.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    exact (h x y z u v w t (hseg t ht)).2.1.differentiableWithinAt
  · rw [interior_Icc]
    intro t ht
    have hs := hseg t ht
    obtain ⟨_,_,a,b,c,d,e,g,hd,he,hg,ha,hb,hc',heq⟩ := h x y z u v w t hs
    change 0 ≤ deriv (deriv (line f x y z u v w)) t
    rw [heq]
    exact hessian_nonneg u v w hs.1 hs.2.1 hs.2.2.1 hd he hg ha hb hc'

/-- The two smaller entries may be interchanged along a feasible open segment.
The endpoint may represent a collinear quartet. -/
theorem swap_strict (hL : Length L) {x y z t : ℝ} (h : Ordered L x y z)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    Strict L (x+t*0) (y+t*(z-y)) (z+t*(y-z)) := by
  rcases h with ⟨hz,hzy,hyx,_,htri⟩
  have hx := hz.trans_le (hzy.trans hyx)
  have hy := hz.trans_le hzy
  have hpx := hL.pos x hx
  simp only [mul_zero,add_zero]
  rcases hzy.eq_or_lt with h'|h'
  · subst z
    have low : L x ≤ L y := hL.anti.antitoneOn hy hx hyx
    have hpy := hL.pos y hy
    simp only [sub_self,mul_zero,add_zero]
    exact ⟨hx,hy,hy,by linarith,by linarith,by linarith⟩
  · have h1 := mul_pos ht.1 (sub_pos.mpr h')
    have h2 := mul_pos (sub_pos.mpr ht.2) (sub_pos.mpr h')
    have hy' : 0 < y+t*(z-y) := by linarith
    have hz' : 0 < z+t*(y-z) := by linarith
    have U : L (y+t*(z-y)) < L z := hL.anti hz hy' (by linarith)
    have V : L (z+t*(y-z)) < L z := hL.anti hz hz' (by linarith)
    have W : L y < L (y+t*(z-y)) := hL.anti hy' hy (by linarith)
    have T : L y < L (z+t*(y-z)) := hL.anti hz' hy (by linarith)
    have low : L x ≤ L y := hL.anti.antitoneOn hy hx hyx
    exact ⟨hx,hy',hz',by linarith,by linarith,by linarith⟩

theorem axis_strict (hL : Length L) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Strict L (1+t*2) (1+t*(-1)) (1+t*(-1)) := by
  have hx : 0 < 1+t*2 := by linarith [ht.1]
  have hy : 0 < 1+t*(-1) := by linarith [ht.2]
  have le : L (1+t*2) ≤ L (1+t*(-1)) := hL.anti.antitoneOn hy hx (by linarith [ht.1])
  have ha := hL.pos _ hx
  exact ⟨hx,hy,hy,by linarith,by linarith,by linarith⟩

structure Inputs (L : ℝ → ℝ) (f : Shape) : Prop where
  length : Length L
  jets : Jets L f
  swap : ∀ x y z : ℝ, f x z y = f x y z
  cyclic : ∀ x y z : ℝ, f x y z = f y z x
  gradient : ∃ a b c : ℝ, ∀ u v w : ℝ, HasDerivAt (line f 1 1 1 u v w) (a*u + b*v + c*w) 0
  boundary : ∀ x y z : ℝ, Ordered L x y z →
    ContinuousOn (line f x y z 0 (z-y) (y-z)) (Icc 0 1)
  analytic : AnalyticOnNhd ℝ (axis f) (Ioo 0 1)
  lower : ∀ t ∈ Ioo (0 : ℝ) 1, 1 + 2*t ≤ axis f t
  deficit : ∃ x y z : ℝ, Ordered L x y z ∧ f x y z < 3

theorem axis_stationary (h : Inputs L f) : HasDerivAt (axis f) 0 0 := by
  obtain ⟨a,b,c,hg⟩ := h.gradient
  have hcy (u v w : ℝ) :
      a*u+b*v+c*w = a*v+b*w+c*u := by
    have e : line f 1 1 1 u v w = line f 1 1 1 v w u := by
      funext t
      exact h.cyclic _ _ _
    have h₀ := hg u v w
    rw [e] at h₀
    exact h₀.unique (hg v w u)
  have zero : a*2+b*(-1)+c*(-1) = 0 := by linarith [hcy 1 0 0,hcy 0 1 0]
  have hh := hg 2 (-1) (-1)
  rw [zero] at hh
  exact hh

theorem axis_convex (h : Inputs L f) {s : ℝ} (hs : s < 1) :
    ConvexOn ℝ (Icc 0 s) (axis f) := by
  apply convexLine h.jets
  · intro t ht
    have st := axis_strict h.length (t := t) ⟨ht.1,ht.2.trans_lt hs⟩
    exact (h.jets _ _ _ _ _ _ t st).1.continuousAt.continuousWithinAt
  · intro t ht
    exact axis_strict h.length ⟨ht.1.le, ht.2.trans hs⟩

theorem axis_min (h : Inputs L f) {s : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) :
    f 1 1 1 ≤ axis f s := by
  have hzero : axis f 0 = f 1 1 1 := by simp
  rcases hs.1.eq_or_lt with e|e
  · rw [← e,hzero]
  · have hh := (axis_convex h hs.2).le_slope_of_hasDerivAt
      (left_mem_Icc.mpr e.le) (right_mem_Icc.mpr e.le) e (axis_stationary h)
    rw [slope_def_field,sub_zero,hzero] at hh
    exact sub_nonneg.mp ((le_div_iff₀ e).mp hh |>.trans' (by simp))

theorem swap_average (h : Inputs L f) {x y z : ℝ} (ord : Ordered L x y z) :
    axis f ((x-1)/2) ≤ f x y z := by
  let g := line f x y z 0 (z-y) (y-z)
  have hc : ConvexOn ℝ (Icc 0 1) g := convexLine h.jets (h.boundary _ _ _ ord)
    (fun _ ht => swap_strict h.length ord ht)
  have hz : g 0 = f x y z := by simp [g,line]
  have ho : g 1 = f x y z := by
    unfold g line
    rw [show x+1*0=x by ring, show y+1*(z-y)=z by ring, show z+1*(y-z)=y by ring]
    exact h.swap _ _ _
  have half : g (1/2) ≤ f x y z := by
    have mid := hc.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
      (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul,hz,ho,mul_zero,mul_one,zero_add] at mid
    linarith
  have heq : axis f ((x-1)/2) = g (1/2) := by
    rw [axis_val]
    unfold g line
    congr 1 <;> linarith [ord.2.2.2.1]
  rw [heq]
  exact half

theorem chamber_parameter {x y z : ℝ} (ord : Ordered L x y z) :
    (x-1)/2 ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨hz,hzy,hyx,hs,htri⟩ := ord
  constructor <;> linarith

theorem min_chamber (h : Inputs L f) {x y z : ℝ} (ord : Ordered L x y z) :
    f 1 1 1 ≤ f x y z :=
  (axis_min h (chamber_parameter ord)).trans (swap_average h ord)

theorem deficit_center (h : Inputs L f) : f 1 1 1 < 3 := by
  obtain ⟨x,y,z,ord,hw⟩ := h.deficit
  exact lt_of_le_of_lt (min_chamber h ord) hw

/-- Only one real analytic continuation is used, along the isosceles axis. -/
theorem strict_axis (h : Inputs L f) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    f 1 1 1 < axis f s := by
  by_contra! hle
  have hc := axis_convex h hs.2
  have on_seg (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) s) : axis f t = f 1 1 1 := by
    have r0 : 0 ≤ t/s := (div_pos ht.1 hs.1).le
    have r1 : t/s ≤ 1 := (div_le_one hs.1).mpr ht.2.le
    have hh := hc.2 (left_mem_Icc.mpr hs.1.le) (right_mem_Icc.mpr hs.1.le)
      (sub_nonneg.mpr r1) r0 (by ring)
    rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,
      div_mul_cancel₀ _ hs.1.ne',show axis f 0 = f 1 1 1 by simp] at hh
    exact le_antisymm (by linarith [mul_le_mul_of_nonneg_left hle r0])
      (axis_min h ⟨ht.1.le,ht.2.trans hs.2⟩)
  have hmid : s/2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hnear : axis f =ᶠ[𝓝 (s/2)] (fun _ => f 1 1 1) := by
    filter_upwards [Ioo_mem_nhds (show 0 < s/2 by linarith [hs.1])
      (show s/2 < s by linarith [hs.1])] with t ht using on_seg t ht
  have all := h.analytic.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const isPreconnected_Ioo hmid hnear
  have hx : (f 1 1 1 - 1)/2 < 1 := by linarith [deficit_center h]
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hx zero_lt_one)
  have hu₀ := lt_of_le_of_lt (le_max_right _ _) hu
  have hu₁ := lt_of_le_of_lt (le_max_left _ _) hu
  have hG := h.lower u ⟨hu₀,hu'⟩
  rw [all (show u ∈ Ioo (0 : ℝ) 1 from ⟨hu₀,hu'⟩)] at hG
  linarith

theorem minimum_iff (h : Inputs L f) {x y z : ℝ} (ord : Ordered L x y z) :
    f x y z = f 1 1 1 ↔ x = y ∧ y = z := by
  obtain ⟨hz,hzy,hyx,hs,htri⟩ := ord
  constructor
  · intro heq
    have hx : x ≤ 1 := by
      by_contra! h'
      have ord : Ordered L x y z := ⟨by assumption,by assumption,by assumption,by assumption,by assumption⟩
      have hh := strict_axis h (s := (x-1)/2) ⟨by linarith,(chamber_parameter ord).2⟩
      exact (lt_of_lt_of_le hh (swap_average h ord)).ne heq.symm
    constructor <;> linarith
  · rintro ⟨e,g⟩
    rw [show x=1 by linarith,show y=1 by linarith,show z=1 by linarith]



/-- Positive pair products before any sorting or common rescaling. -/
def Feasible (L : ℝ → ℝ) (x y z : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ L x ≤ L y + L z ∧ L y ≤ L x + L z ∧ L z ≤ L x + L y

def Result (f : Shape) (x y z : ℝ) : Prop :=
  f 1 1 1 / 3 ≤ f x y z / (x+y+z) ∧
  (f x y z / (x+y+z) = f 1 1 1 / 3 ↔ x=y ∧ y=z)

def Homogeneous (f : Shape) : Prop :=
  ∀ c x y z : ℝ, 0 < c → 0 < x → 0 < y → 0 < z → f (c*x) (c*y) (c*z) = c*f x y z

theorem ordered_result (h : Inputs L f) (hom : Homogeneous f)
    (scale : ∀ c x : ℝ, 0 < c → 0 < x → L (c*x) = L c * L x)
    {x y z : ℝ} (adm : Feasible L x y z) (hyx : y ≤ x) (hzy : z ≤ y) :
    Result f x y z := by
  obtain ⟨hx,hy,hz,_,_,ht⟩ := adm
  let c := 3/(x+y+z)
  have hc : 0 < c := by unfold c; positivity
  have hs : c*x + c*y + c*z = 3 := by
    rw [← mul_add,← mul_add]
    exact div_mul_cancel₀ _ (by positivity)
  have htri : L (c*z) ≤ L (c*x) + L (c*y) := by
    rw [scale c z hc hz,scale c x hc hx,scale c y hc hy,← mul_add]
    exact mul_le_mul_of_nonneg_left ht (h.length.pos c hc).le
  have hnorm : Ordered L (c*x) (c*y) (c*z) :=
    ⟨mul_pos hc hz,mul_le_mul_of_nonneg_left hzy hc.le,
     mul_le_mul_of_nonneg_left hyx hc.le,hs,htri⟩
  have rat : f x y z / (x+y+z) = f (c*x) (c*y) (c*z) / 3 := by
    rw [hom c x y z hc hx hy hz]
    unfold c
    ring
  unfold Result
  rw [rat,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<3),
    div_left_inj' (by norm_num : (3:ℝ) ≠ 0)]
  refine ⟨min_chamber h hnorm, ?_⟩
  rw [minimum_iff h hnorm, mul_right_inj' hc.ne', mul_right_inj' hc.ne']

theorem cycle_feasible {x y z : ℝ} (hm : Feasible L x y z) :
    Feasible L y z x := by
  obtain ⟨hx,hy,hz,ha,hb,hc⟩ := hm
  exact ⟨hy,hz,hx,by linarith,by linarith,ha⟩

theorem cycle_result (h : Inputs L f) {x y z : ℝ} (hr : Result f y z x) :
    Result f x y z := by
  unfold Result at *
  rw [h.cyclic x y z,show x+y+z = y+z+x by ring]
  exact ⟨hr.1,hr.2.trans ⟨fun ⟨a,b⟩ => ⟨b.symm.trans a.symm,a⟩,
    fun ⟨a,b⟩ => ⟨b,(a.trans b).symm⟩⟩⟩

theorem max_result (h : Inputs L f) (hom : Homogeneous f)
    (scale : ∀ c x : ℝ, 0 < c → 0 < x → L (c*x) = L c * L x)
    {x y z : ℝ} (hm : Feasible L x y z) (h₁ : y ≤ x) (h₂ : z ≤ x) :
    Result f x y z := by
  rcases le_total z y with hzy|hyz
  · exact ordered_result h hom scale hm h₁ hzy
  · have hm' : Feasible L x z y := by
      obtain ⟨hx,hy,hz,ha,hb,hc⟩ := hm
      exact ⟨hx,hz,hy,by linarith,hc,hb⟩
    have hh := ordered_result h hom scale hm' h₂ hyz
    unfold Result at hh
    rw [h.swap x y z,show x+z+y=x+y+z by ring] at hh
    exact ⟨hh.1,hh.2.trans ⟨fun ⟨a,b⟩ => ⟨a.trans b,b.symm⟩,
      fun ⟨a,b⟩ => ⟨a.trans b,b.symm⟩⟩⟩

/-- Unique minimizing shape in all positive triples whose transformed
lengths form a triangle, including collinear boundary shapes. -/
theorem tetrahedral_minimum {p : ℝ} (hp : 0 < p)
    (h : Inputs (fun u : ℝ => u ^ ((-1:ℝ)/p)) f) (hom : Homogeneous f)
    {x y z : ℝ} (hm : Feasible (fun u : ℝ => u ^ ((-1:ℝ)/p)) x y z) :
    Result f x y z := by
  have scale : ∀ c u : ℝ, 0 < c → 0 < u →
      (c*u)^((-1:ℝ)/p) = c^((-1:ℝ)/p)*u^((-1:ℝ)/p) :=
    fun _ _ hc hu => Real.mul_rpow hc.le hu.le
  have hi := {h with length := powerLength p hp}
  rcases le_total y x with h₁|h₁
  · rcases le_total z x with h₂|h₂
    · exact max_result hi hom scale hm h₁ h₂
    · exact cycle_result hi (cycle_result hi (max_result hi hom scale
        (cycle_feasible (cycle_feasible hm)) h₂ (h₁.trans h₂)))
  · rcases le_total z y with h₂|h₂
    · exact cycle_result hi (max_result hi hom scale (cycle_feasible hm) h₂ h₁)
    · exact cycle_result hi (cycle_result hi (max_result hi hom scale
        (cycle_feasible (cycle_feasible hm)) (h₁.trans h₂) h₂))



/-! A common Hessian can be used instead of separate witnesses on the lines.
The following conversion differentiates scale invariance of the first derivatives
and isolates the three mixed-sign assumptions. -/

structure Hessian where
  xx : Shape
  yy : Shape
  zz : Shape
  xy : Shape
  xz : Shape
  yz : Shape

def Mixed (L : ℝ → ℝ) (M : Hessian) : Prop :=
  ∀ x y z, Strict L x y z → M.xy x y z ≤ 0 ∧ M.xz x y z ≤ 0 ∧ M.yz x y z ≤ 0

def Radial (L : ℝ → ℝ) (A B C : Shape) : Prop :=
  ∃ grad : Shape, ∀ x y z, Strict L x y z →
    (∀ r : ℝ, 0 < r → grad (r*x) (r*y) (r*z) = grad x y z) ∧
    HasDerivAt (fun r : ℝ => grad (r*x) (r*y) (r*z)) (A x y z*x + B x y z*y + C x y z*z) 1

structure SecondOrder (L : ℝ → ℝ) (f : Shape) (M : Hessian) : Prop where
  first : Radial L M.xx M.xy M.xz
  second : Radial L M.xy M.yy M.yz
  third : Radial L M.xz M.yz M.zz
  chain : ∀ x y z u v w t : ℝ, ∀ i j k : ℝ,
    i = x+t*u → j = y+t*v → k = z+t*w → Strict L i j k →
    DifferentiableAt ℝ (line f x y z u v w) t ∧
    DifferentiableAt ℝ (deriv (line f x y z u v w)) t ∧
    deriv (deriv (line f x y z u v w)) t =
      M.xx i j k*u^2 + M.yy i j k*v^2 + M.zz i j k*w^2 +
      2*M.xy i j k*u*v + 2*M.xz i j k*u*w + 2*M.yz i j k*v*w

theorem row_zero {A B C : Shape} {x y z : ℝ} (h : Radial L A B C) (st : Strict L x y z) :
    A x y z*x + B x y z*y + C x y z*z = 0 := by
  obtain ⟨grad,hg⟩ := h
  obtain ⟨hs,hd⟩ := hg x y z st
  have he : (fun r : ℝ => grad (r*x) (r*y) (r*z)) =ᶠ[𝓝 1] (fun _ => grad x y z) := by
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1)] with r hr using hs r hr
  exact hd.unique ((hasDerivAt_const (1:ℝ) (grad x y z)).congr_of_eventuallyEq he)

theorem jets_of_mixed {M : Hessian} (h : SecondOrder L f M) (mix : Mixed L M) :
    Jets L f := by
  intro x y z u v w t st
  obtain ⟨ha,hb,hc⟩ := h.chain x y z u v w t _ _ _ rfl rfl rfl st
  obtain ⟨hd,he,hg⟩ := mix _ _ _ st
  exact ⟨ha,hb,_,_,_,_,_,_,hd,he,hg,row_zero h.first st,row_zero h.second st,
    row_zero h.third st,hc⟩

end TetraShape
