import EdgeRate
open Real Set Filter Topology
noncomputable section
namespace Edge

theorem angle_gap {θ : ℝ} (ht : 0 < θ) (hu : θ ≤ 1/2) :
    |-log (1 - sin θ ^ 2) - θ^2| ≤ 2*θ^4 := by
  let g := sin θ ^ 2
  have g0 : 0 ≤ g := sq_nonneg _
  have g1 : g ≤ θ^2 := Real.sin_sq_le_sq
  have gm : g ≤ 1/2 := by nlinarith
  have a : 0 < 1-g := by linarith
  have gl : θ^2-θ^4 ≤ g := by
    have h := Real.sin_gt_sub_cube ht (by linarith)
    have h0 : 0 ≤ θ-θ^3/4 := by nlinarith [mul_le_mul_of_nonneg_right (show θ^2 ≤ 1 by nlinarith) ht.le]
    have h1 := pow_le_pow_left₀ h0 h.le 2
    change θ^2 - θ^4 ≤ sin θ ^ 2
    linarith [sq_nonneg (θ^3), sq_nonneg (θ^2)]
  have l := Real.log_le_sub_one_of_pos a
  have u := Real.log_le_sub_one_of_pos (inv_pos.mpr a)
  rw [Real.log_inv] at u
  have e : (1-g)⁻¹-1 ≤ g+2*g^2 := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ a]
    nlinarith [mul_nonneg (sub_nonneg.mpr gm) (sq_nonneg g)]
  change |-log (1-g) - θ^2| ≤ 2*θ^4
  rw [abs_le]
  constructor <;> linarith [pow_le_pow_left₀ g0 g1 2, sq_nonneg (θ^2)]

theorem fractional {θ : ℝ} (ht : 0 < θ) :
    (sin θ ^ 2) ^ ((16:ℝ)/15) ≤ θ^2 * θ^((2:ℝ)/15) := by
  apply (Real.rpow_le_rpow (sq_nonneg (sin θ)) Real.sin_sq_le_sq
    (by norm_num : (0:ℝ) ≤ 16/15)).trans
  rw [← Real.rpow_natCast_mul ht.le, ← Real.rpow_natCast θ 2,
    ← Real.rpow_add ht]
  norm_num

theorem relative {θ I C : ℝ} (ht : 0 < θ) (hu : θ ≤ 1/2) (hc : 0 ≤ C)
    (lo : 0 ≤ I - -log (1-sin θ ^ 2))
    (hi : I - -log (1-sin θ ^ 2) ≤ C * (sin θ ^ 2) ^ ((16:ℝ)/15)) :
    |I/θ^2 - 1| ≤ (C+2)*θ^((2:ℝ)/15) := by
  have h := abs_le.mp (angle_gap ht hu)
  have f := mul_le_mul_of_nonneg_left (fractional ht) hc
  have e : θ^4 ≤ θ^2 * θ^((2:ℝ)/15) := by
    rw [← Real.rpow_natCast θ 2, ← Real.rpow_add ht, ← Real.rpow_natCast θ 4]
    exact Real.rpow_le_rpow_of_exponent_ge ht (by linarith) (by norm_num)
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add,
    le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  constructor <;> linarith

theorem finite_row {θ I C E rate : ℝ} (ht : 0 < θ)
    (h : |I/θ^2 - 1| ≤ C * θ^((2:ℝ)/15)) (err : |rate-I| ≤ E) :
    |rate/θ^2 - 1| ≤ C * θ^((2:ℝ)/15) + E / θ^2 := by
  have l : |(rate-I)/θ^2| ≤ E/θ^2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < θ^2)]
    exact div_le_div_of_nonneg_right err (sq_nonneg _)
  rw [show rate/θ^2-1 = I/θ^2 - 1 + (rate-I)/θ^2 by ring]
  exact (abs_add_le ..).trans (add_le_add h l)

theorem root_error {θ rate ε : ℝ} (ht : 0 < θ) (hp : 0 ≤ rate)
    (err : |rate/θ^2 - 1| ≤ ε) : |√rate/θ - 1| ≤ ε := by
  have hs : (√rate/θ)^2 = rate/θ^2 := by rw [div_pow, Real.sq_sqrt hp]
  rw [← hs, show (√rate/θ)^2-1=(√rate/θ-1)*(√rate/θ+1) by ring, abs_mul, abs_of_pos (by positivity : 0 < √rate/θ+1)] at err
  have l : 0 ≤ √rate/θ := by positivity
  nlinarith [mul_nonneg (abs_nonneg (√rate/θ-1)) l]

end Edge
