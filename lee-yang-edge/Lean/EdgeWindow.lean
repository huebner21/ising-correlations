import EdgeAngle
open Real Set Filter Topology
noncomputable section
namespace EdgeWindow

/-- The order times the angular error, and the finite-order logarithm. -/
def L (r a : ℝ) := log (2 + r*a)
def W (r a : ℝ) := r*(a*a^((1:ℝ)/15)) + L r a
def shift (r a B : ℝ) := √(B * W r a / r)

lemma half_log_two : 1/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

lemma L_ge {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) : log 2 ≤ L r a :=
  log_le_log (by norm_num) (le_add_of_nonneg_right (mul_nonneg hr ha))

lemma L_pos {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) : 0 < L r a :=
  lt_of_lt_of_le (by norm_num) (half_log_two.trans (L_ge hr ha))

lemma L_le_W {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) : L r a ≤ W r a :=
  le_add_of_nonneg_left (by positivity)

lemma W_pos {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) : 0 < W r a :=
  (L_pos hr ha).trans_le (L_le_W hr ha)

lemma W_dbl {r a : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) : W (2*r) a ≤ 2* W r a := by
  have h := log_le_log (show 0 < 2+2*r*a by positivity)
    (show 2+2*r*a ≤ (2+r*a)^2 by nlinarith [mul_nonneg hr ha, sq_nonneg (r*a)])
  rw [Real.log_pow] at h
  norm_num at h
  unfold W L
  linarith

lemma L_order {r a : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (hu : a ≤ 1) :
    L r a ≤ 2*log (2*r) := by
  have r0 : 0 ≤ r := by linarith
  have h := log_le_log (show 0 < 2+r*a by positivity)
    (show 2+r*a ≤ (2*r)^2 by nlinarith)
  rw [Real.log_pow] at h
  norm_num at h
  exact h

lemma W_magnitude {r a : ℝ} (hr : 0 ≤ r) (ha : 0 < a) :
    r*(a^((8:ℝ)/15))^2 ≤ W r a := by
  rw [← Real.rpow_mul_natCast ha.le]
  have e : a^((8:ℝ)/15 * (↑(2:ℕ):ℝ)) = a*a^((1:ℝ)/15) := by
    rw [show (8:ℝ)/15 * (↑(2:ℕ):ℝ) = 1+1/15 by norm_num, Real.rpow_add ha, Real.rpow_one]
  rw [e]
  exact le_add_of_nonneg_right (L_pos hr ha.le).le

lemma shift_sq {r a B : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hB : 0 < B) :
    r * shift r a B ^ 2 = B * W r a := by
  have h := W_pos hr.le ha
  unfold shift
  rw [Real.sq_sqrt (by positivity)]
  field_simp

lemma shift_pos {r a B : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hB : 0 < B) :
    0 < shift r a B := by
  have h := W_pos hr.le ha
  unfold shift
  positivity

/-- A displacement with quadratic cost dominating the local oscillation.
    A is a uniform constant for the variation estimate, B sets the tilt size. -/
theorem oscillation {r a A B d Q P : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hB : 0 < B) (hAB : 4*A^2 ≤ B) (hd : d = shift r a B)
    (hsmall : A*d^((1:ℝ)/7) ≤ 1/2)
    (hvar : P-Q ≤ A*d*(a^((8:ℝ)/15) + d*d^((1:ℝ)/7))) :
    P-Q ≤ d^2 := by
  have hd0 : 0 < d := hd.symm ▸ shift_pos hr ha.le hB
  have hs : r*d^2 = B*W r a := by rw [hd, shift_sq hr ha.le hB]
  have h1 : (2*A*a^((8:ℝ)/15))^2 ≤ d^2 := by
    apply le_of_mul_le_mul_left _ hr
    calc
      _ = 4*A^2 * (r*(a^((8:ℝ)/15))^2) := by ring
      _ ≤ B * W r a := mul_le_mul hAB (W_magnitude hr.le ha) (by positivity) hB.le
      _ = _ := hs.symm
  have h2 : 2*A*a^((8:ℝ)/15) ≤ d := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hsmall (sq_nonneg d), mul_le_mul_of_nonneg_right h2 hd0.le]

/-- Passing from the displaced to the original logarithmic window. -/
theorem scale_log {r a P A B : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (ha1 : a ≤ 1)
    (hP : 0 ≤ P) (hA : 0 ≤ A) (hB : A ≤ B)
    (hlarge : A*log (3+2*B) ≤ (B-A)*log 2)
    (hsize : r*P ≤ r*(3*a)+B*W r a) : A*L r P ≤ B*L r a := by
  have b0 := hA.trans hB
  have hpow : a^((1:ℝ)/15) ≤ 1 :=
    Real.rpow_le_one ha.le ha1 (by norm_num)
  have hl : L r a ≤ 2 + r*a := Real.log_le_self (by positivity)
  have hw : W r a ≤ 2*(2+r*a) := by
    unfold W
    nlinarith [mul_le_mul_of_nonneg_left hpow (mul_nonneg hr ha.le)]
  have he : 2+r*P ≤ (3+2*B)*(2+r*a) := by
    linarith [mul_le_mul_of_nonneg_left hw b0]
  have h := Real.log_le_log (by positivity) he
  rw [Real.log_mul (by positivity) (by positivity)] at h
  have t := mul_le_mul_of_nonneg_left (L_ge hr ha.le) (sub_nonneg.mpr hB)
  unfold L at *
  linarith [mul_le_mul_of_nonneg_left h hA]

end EdgeWindow
