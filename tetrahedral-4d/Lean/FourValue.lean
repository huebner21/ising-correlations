import FourShape
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Reduction of the symmetric simplex coefficient to a logarithmic integral

Use the total mass t of the first two coordinates and the fraction s assigned
to the first. On the open square the Jacobian t cancels the radial factor.
The slice integral splits into two logarithms exchanged by reflection.
-/

open MeasureTheory Set FourShape
noncomputable section
namespace FourValue

def square : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo 0 1

def chart (p : ℝ × ℝ) : ℝ × ℝ := (p.1*p.2,(1-p.1)*p.2)

private def coords (q : ℝ × ℝ) : ℝ × ℝ := (q.1/(q.1+q.2), q.1+q.2)

theorem third_chart (p : ℝ × ℝ) : third (chart p) = 1-p.2 := by
  unfold chart third
  dsimp
  ring

theorem chart_mem {p : ℝ × ℝ} (hp : p ∈ square) : chart p ∈ simplex := by
  exact ⟨mul_pos hp.1.1 hp.2.1, mul_pos (sub_pos.mpr hp.1.2) hp.2.1,
    by rw [third_chart]; exact sub_pos.mpr hp.2.2⟩

private theorem coords_chart {p : ℝ × ℝ} (hp : p ∈ square) : coords (chart p) = p := by
  have ht := hp.2.1
  unfold coords chart
  dsimp
  rw [show p.1*p.2 + (1-p.1)*p.2 = p.2 by ring, mul_div_cancel_right₀ _ ht.ne']

theorem chart_inj : InjOn chart square := by
  intro p hp q hq h
  exact (coords_chart hp).symm.trans ((congrArg coords h).trans (coords_chart hq))

theorem image_chart : chart '' square = simplex := by
  refine Subset.antisymm (image_subset_iff.mpr (fun _ hp => chart_mem hp)) ?_
  rintro q ⟨hx,hy,hz⟩
  have ht := add_pos hx hy
  unfold third at hz
  have hlt : q.1 + q.2 < 1 := by linarith
  refine ⟨coords q, ⟨⟨div_pos hx ht, (div_lt_one ht).mpr (by linarith)⟩, ht, hlt⟩, ?_⟩
  ext <;> simp only [coords, chart] <;> field_simp
  ring

/-- The area element in (s,t) coordinates is t ds dt. -/
theorem chart_jacobian (p : ℝ × ℝ) :
    DifferentiableAt ℝ chart p ∧ (fderiv ℝ chart p).det = p.2 := by
  have hs := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have ht := hasFDerivAt_snd (𝕜 := ℝ) (p := p)
  have h := (hs.mul ht).prodMk (((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).sub hs).mul ht)
  refine ⟨h.differentiableAt, ?_⟩
  rw [show fderiv ℝ chart p = _ from h.fderiv]
  unfold ContinuousLinearMap.det
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, smul_eq_mul]
  ring

def poly (s : ℝ) : ℝ := 1-s+s^2

def radial (p : ℝ × ℝ) : ℝ := (1-poly p.1*p.2)⁻¹

theorem cancel_radial {p : ℝ × ℝ} (hp : p ∈ square) :
    |(fderiv ℝ chart p).det| • kernel 1 1 1 (chart p) = radial p := by
  rw [(chart_jacobian p).2, abs_of_pos hp.2.1, smul_eq_mul]
  simp only [kernel, third_chart, div_one, radial]
  simp only [chart]
  rw [show (1-p.1)*p.2*(1-p.2) + (1-p.2)*(p.1*p.2) + p.1*p.2*((1-p.1)*p.2) =
    p.2*(1-poly p.1*p.2) by unfold poly; ring, mul_inv, ← mul_assoc, mul_inv_cancel₀ hp.2.1.ne',
    one_mul]

theorem square_measurable : MeasurableSet square :=
  measurableSet_Ioo.prod measurableSet_Ioo

theorem square_integral :
    IntegrableOn radial square ∧
    (∫ p in simplex, kernel 1 1 1 p) = ∫ p in square, radial p := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) volume
  have hd : ∀ p ∈ square, HasFDerivWithinAt chart (fderiv ℝ chart p) square p :=
    fun p _ => (chart_jacobian p).1.hasFDerivAt.hasFDerivWithinAt
  have hi := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    square_measurable hd chart_inj (kernel 1 1 1)
  have he := integral_image_eq_integral_abs_det_fderiv_smul volume
    square_measurable hd chart_inj (kernel 1 1 1)
  rw [image_chart] at hi he
  exact ⟨(hi.mp center_integrable).congr_fun (fun _ hp => cancel_radial hp) square_measurable,
    he.trans (setIntegral_congr_fun square_measurable (fun _ hp => cancel_radial hp))⟩

theorem poly_pos (s : ℝ) : 0 < poly s := by
  unfold poly
  nlinarith [sq_nonneg (2*s-1)]

def logTerm (s : ℝ) : ℝ := -Real.log s / poly s

theorem logTerm_integrable : IntervalIntegrable logTerm volume 0 1 := by
  have hc : Continuous (fun s => (poly s)⁻¹) :=
    Continuous.inv₀ (by unfold poly; fun_prop) (fun s => (poly_pos s).ne')
  unfold logTerm
  simp_rw [div_eq_mul_inv]
  exact intervalIntegral.intervalIntegrable_log'.neg.mul_continuousOn hc.continuousOn

/-- At fixed s the radial integral is elementary. Only values in the open
interval are needed, so neither logarithm is evaluated at a singularity. -/
theorem slice {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    (∫ t in Ioo (0 : ℝ) 1, radial (s,t)) = logTerm s + logTerm (1-s) := by
  have hs' := sub_pos.mpr hs.2
  have h := intervalIntegral.integral_comp_sub_mul (a := 0) (b := 1)
    (fun x : ℝ => x⁻¹) (poly_pos s).ne' 1
  rw [mul_one, mul_zero, sub_zero, show 1 - poly s = s*(1-s) by unfold poly; ring,
    integral_inv_of_pos (mul_pos hs.1 hs') zero_lt_one, one_div, Real.log_inv,
    Real.log_mul hs.1.ne' hs'.ne', smul_eq_mul] at h
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  refine h.trans ?_
  unfold logTerm
  rw [show poly (1-s) = poly s by unfold poly; ring]
  ring

theorem double_log :
    (∫ s in Ioo (0 : ℝ) 1, logTerm s + logTerm (1-s)) =
      2 * ∫ s in (0 : ℝ)..1, logTerm s := by
  have hi : IntervalIntegrable (fun s => logTerm (1-s)) volume 0 1 := by
    simpa only [sub_self, sub_zero] using (logTerm_integrable.comp_sub_left 1).symm
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add logTerm_integrable hi, intervalIntegral.integral_comp_sub_left,
    sub_self, sub_zero, two_mul]

/-- Fubini, the radial slice, and reflection in the midpoint. -/
theorem center_reduction :
    (∫ p in simplex, kernel 1 1 1 p) = 2 * ∫ s in (0 : ℝ)..1, logTerm s := by
  have h := setIntegral_prod radial (μ := volume) (ν := volume)
    (s := Ioo 0 1) (t := Ioo 0 1) square_integral.1
  exact square_integral.2.trans (h.trans
    ((setIntegral_congr_fun measurableSet_Ioo (fun _ hs => slice hs)).trans double_log))

/-- The equal-parameter coefficient in its one-dimensional form. -/
theorem value :
    coefficient 1 1 1 = (2/9 : ℝ) * ∫ s in (0 : ℝ)..1, -Real.log s / (1-s+s^2) := by
  unfold coefficient
  rw [center_reduction]
  unfold logTerm poly
  ring

theorem value_open :
    coefficient 1 1 1 = (2/9 : ℝ) * ∫ s in Ioo (0 : ℝ) 1, -Real.log s / (1-s+s^2) := by
  rw [value, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]

end FourValue
