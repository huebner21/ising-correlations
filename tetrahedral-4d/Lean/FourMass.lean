import FourShape
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Normalization of the reciprocal simplex Jacobian

In barycentric coordinates (u,v,w), take reciprocals and renormalize
to sum one. This involution has positive Jacobian uvw/(vw+wu+uv)³.
Its integral is the area of the open simplex.
-/

open MeasureTheory Set FourShape
noncomputable section
namespace FourMass

def denom (p : ℝ × ℝ) : ℝ := p.2 * third p + third p * p.1 + p.1 * p.2

def density (p : ℝ × ℝ) : ℝ := p.1*p.2*third p / (denom p)^3

def reciprocal (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2 * third p * (denom p)⁻¹, third p * p.1 * (denom p)⁻¹)

theorem denom_pos {p : ℝ × ℝ} (hp : p ∈ simplex) : 0 < denom p := by
  obtain ⟨hu,hv,hw⟩ := hp
  unfold denom
  positivity

theorem density_pos {p : ℝ × ℝ} (hp : p ∈ simplex) : 0 < density p := by
  have hd := denom_pos hp
  obtain ⟨hu,hv,hw⟩ := hp
  unfold density
  positivity

theorem third_reciprocal {p : ℝ × ℝ} (hp : p ∈ simplex) :
    third (reciprocal p) = p.1 * p.2 * (denom p)⁻¹ := by
  have hd := denom_pos hp
  change 1 - third p * p.1 * (denom p)⁻¹ - p.2 * third p * (denom p)⁻¹ = _
  field_simp
  unfold denom
  ring

theorem reciprocal_mem {p : ℝ × ℝ} (hp : p ∈ simplex) : reciprocal p ∈ simplex := by
  have hd := denom_pos hp
  have he := third_reciprocal hp
  obtain ⟨hu,hv,hw⟩ := hp
  change 0 < (reciprocal p).1 ∧ 0 < (reciprocal p).2 ∧ 0 < third (reciprocal p)
  rw [he]
  simp only [reciprocal]
  exact ⟨by positivity, by positivity, by positivity⟩

theorem reciprocal_twice {p : ℝ × ℝ} (hp : p ∈ simplex) :
    reciprocal (reciprocal p) = p := by
  have hd := denom_pos hp
  have he := third_reciprocal hp
  obtain ⟨hu,hv,hw⟩ := hp
  have d : denom (reciprocal p) = p.1*p.2*third p / (denom p)^2 := by
    rw [denom]
    rw [he]
    simp only [reciprocal]
    field_simp
    unfold third
    ring
  rw [reciprocal]
  rw [he, d]
  ext <;> simp only [reciprocal] <;> field_simp

theorem reciprocal_inj : InjOn reciprocal simplex := by
  intro p hp q hq h
  exact (reciprocal_twice hp).symm.trans ((congrArg reciprocal h).trans (reciprocal_twice hq))

theorem image_reciprocal : reciprocal '' simplex = simplex :=
  Subset.antisymm (image_subset_iff.mpr (fun _ hp => reciprocal_mem hp))
    (fun p hp => ⟨reciprocal p, reciprocal_mem hp, reciprocal_twice hp⟩)

private theorem det_plane (f : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    f.det = (f (1,0)).1 * (f (0,1)).2 - (f (0,1)).1 * (f (1,0)).2 := by
  change LinearMap.det f.toLinearMap = _
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

theorem jacobian {p : ℝ × ℝ} (hp : p ∈ simplex) :
    DifferentiableAt ℝ reciprocal p ∧ (fderiv ℝ reciprocal p).det = density p := by
  have hd := denom_pos hp
  have hu := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have hv := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have hw := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).sub hv).sub hu
  have ha := hv.mul hw
  have hb := hw.mul hu
  have hm := (ha.add hb).add (hu.mul hv)
  have hi := (hasDerivAt_inv hd.ne').comp_hasFDerivAt p hm
  have hf := (ha.mul hi).prodMk (hb.mul hi)
  refine ⟨hf.differentiableAt, ?_⟩
  rw [show fderiv ℝ reciprocal p = _ from hf.fderiv, det_plane]
  simp [density, smul_eq_mul]
  field_simp [hd.ne']
  unfold denom third
  ring

theorem simplex_area : volume.real simplex = 1/2 := by
  have he : simplex = regionBetween (fun _ : ℝ => (0 : ℝ)) (fun u => 1-u) (Ioc 0 1) := by
    ext p
    change (0 < p.1 ∧ 0 < p.2 ∧ 0 < third p) ↔
      (0 < p.1 ∧ p.1 ≤ 1) ∧ (0 < p.2 ∧ p.2 < 1-p.1)
    unfold third
    constructor
    · rintro ⟨hu,hv,hw⟩
      exact ⟨⟨hu, by linarith⟩, hv, by linarith⟩
    · rintro ⟨⟨hu,_⟩, hv, h⟩
      exact ⟨hu,hv,by linarith⟩
  have h₀ : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Ioc 0 1) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₁ : IntegrableOn (fun u : ℝ => 1-u) (Ioc 0 1) :=
    (continuous_const.sub continuous_id).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [Measure.real, he, Measure.volume_eq_prod, volume_regionBetween_eq_integral h₀ h₁
    measurableSet_Ioc (fun _ hx => sub_nonneg.mpr hx.2)]
  simp only [Pi.sub_apply, sub_zero, ← intervalIntegral.integral_of_le zero_le_one]
  rw [intervalIntegral.integral_sub (by exact continuous_const.intervalIntegrable _ _)
      (by exact continuous_id.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const]
  norm_num

/-- The area formula transports uniform simplex area to this density. -/
theorem reciprocal_substitution (g : ℝ × ℝ → ℝ) :
    (∫ p in simplex, g p) = ∫ p in simplex, density p * g (reciprocal p) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) volume
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume simplex_open.measurableSet
    (f := reciprocal) (f' := fderiv ℝ reciprocal)
    (fun p hp => (jacobian hp).1.hasFDerivAt.hasFDerivWithinAt) reciprocal_inj g
  rw [image_reciprocal] at h
  refine h.trans (setIntegral_congr_fun simplex_open.measurableSet ?_)
  intro p hp
  simp only [(jacobian hp).2, abs_of_pos (density_pos hp), smul_eq_mul]

/-- The total mass of the Jacobian density is one half. -/
theorem mass : (∫ p in simplex, density p) = (1/2 : ℝ) := by
  have h := reciprocal_substitution (fun _ => 1)
  simp only [setIntegral_const, smul_eq_mul, mul_one, simplex_area] at h
  exact h.symm

theorem density_integrable : IntegrableOn density simplex := by
  by_contra h
  have contra := integral_undef h
  rw [mass] at contra
  norm_num at contra

end FourMass
