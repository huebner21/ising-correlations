import EdgeCentral
import EdgeKernel

open Real MeasureTheory Set
noncomputable section
namespace EdgeWindow

/-- Turn the two inequalities of the bulk lemma into the comparison used
    in the central-entry argument. We allow distinct prefactors by taking
    a common majorant C. -/
theorem Bulk.of_moments {r H M Q C A : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ Q)
    (hm : 0 < M) (hc : 0 < C) (ha : 7 ≤ A)
    (hca : log C ≤ (A-7)*log 2)
    (lo : M*exp (-(r*Q)) ≤ H*C*(1+r*Q)*(log (2*(1+r*Q)))^3)
    (hi : H ≤ M*exp (-(r*Q))*C*(1+r*Q)) : Bulk r H M Q A := by
  let N := 1+r*Q
  have hn : 1 ≤ N := le_add_of_nonneg_right (by positivity)
  have hn0 : 0 < N := by linarith
  have hn2 : 1 < 2*N := by linarith
  have hlog := log_pos hn2
  have hh : 0 < H := by
    by_contra! h
    have hu := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h hc.le) hn0.le)
      (pow_nonneg hlog.le 3)
    exact (not_lt.mpr hu) (lt_of_lt_of_le (by positivity) lo)
  have hb : log C ≤ (A-7)*L r Q :=
    hca.trans (mul_le_mul_of_nonneg_left (L_ge hr hq) (by linarith))
  have hl : log N ≤ L r Q :=
    log_le_log hn0 (by unfold N; linarith)
  have hm2 : log (log (2*N)) ≤ 2*L r Q := by
    have u := log_le_log hlog
      ((Real.log_le_self (show 0 ≤ 2*N by positivity)).trans
        (show 2*N ≤ (2+r*Q)^2 by unfold N; nlinarith [mul_nonneg hr hq]))
    rw [log_pow] at u
    norm_num at u
    exact u
  change M*exp (-(r*Q)) ≤ H*C*N*(log (2*N))^3 at lo
  change H ≤ M*exp (-(r*Q))*C*N at hi
  have u := log_le_log (by positivity) lo
  have v := log_le_log hh hi
  rw [log_mul hm.ne' (exp_pos _).ne',log_exp,
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) hn0.ne',
    log_mul hh.ne' hc.ne'] at u
  rw [log_mul (by positivity) hn0.ne',log_mul (by positivity) hc.ne',
    log_mul hm.ne' (exp_pos _).ne',log_exp] at v
  norm_num at u
  exact ⟨hh,hm,by linarith,by linarith [L_pos hr hq]⟩

/-- Xu's lower count is applied inside its allowed height window. -/
theorem count_window {n θ Q : ℝ} (hn : 0 < n)
    (hq : θ^2 ≤ Q) :
    let N := 1+n*Q
    let ell := 1/(2*N)
    0 < ell ∧ ell ≤ 1/2 ∧ (1+ell)*θ ≤ √(θ^2+2/n) := by
  let N := 1+n*Q
  let l := 1/(2*N)
  have n1 : 1 ≤ N := le_add_of_nonneg_right (mul_nonneg hn.le (by nlinarith))
  have n0 : 0 < N := by linarith
  have l0 : 0 < l := by unfold l; positivity
  have l1 : l ≤ 1/2 := by unfold l; gcongr; linarith
  have nm : n*θ^2 ≤ N := by unfold N; nlinarith
  have nl : l*N = 1/2 := by unfold l; field_simp
  have e : (2*l+l^2)*(n*θ^2) ≤ 2 := by
    calc
      _ ≤ 3*l*N := mul_le_mul (by nlinarith) nm (by positivity) (by positivity)
      _ ≤ _ := by linarith
  refine ⟨l0,l1,Real.le_sqrt_of_sq_le ?_⟩
  apply le_of_mul_le_mul_left _ hn
  rw [mul_add n, mul_div_cancel₀ _ hn.ne']
  change n*((1+l)*θ)^2 ≤ _
  linarith
/-- The measured moment inputs to the bulk lemma. The lower height count is
    Xu's estimate after absorbing the binomial normalization and enlarging C.
    Only a mass bound, not an estimate on any moment, is supplied. -/
theorem Bulk.of_zero_law {μ : Measure ℝ} [IsFiniteMeasure μ] {n : ℕ}
    {Q M c C A θ a : ℝ} (hQ : 0 ≤ Q) (hm : 0 < M) (hc : 0 < c) (hC : 0 < C)
    (hA : 7 ≤ A) (hca : log C ≤ (A-7)*log 2)
    (ht : 0 ≤ θ) (ha : θ ≤ a) (hu : a^2 ≤ 1/2)
    (hd : (n:ℝ)*(a^2-θ^2) = 2) (he : cos θ ^ 2 = exp (-Q))
    (hs : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) (exp (-Q)))
    (hfield : (∫ x, 1 / (1+n*(1-x)) ∂μ) ≤ M / √(n:ℝ))
    (hnorm : 1 / √(n:ℝ) ≤ C*c)
    (hcount : c*M*exp 4 ≤ μ.real (Icc (cos a^2) 1) * C * (1+n*Q) *
      (log (2*(1+n*Q)))^3) :
    Bulk n ((∫ x, x^n ∂μ)/c) M Q A := by
  apply Bulk.of_moments (Nat.cast_nonneg n) hQ hm hC hA hca
  · have hs' : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := by
      filter_upwards [hs] with x hx
      exact ⟨hx.1,hx.2.trans (exp_le_one_iff.mpr (by linarith))⟩
    have low := EdgeKernel.lower_integral ht ha hu hd hs'
    rw [he] at low
    have ht' : 1 < 2*(1+n*Q) := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hQ]
    have hl := log_pos ht'
    rw [← mul_neg,Real.exp_nat_mul]
    apply le_of_mul_le_mul_left _ hc
    calc
      _ = c*M*exp 4*(exp (-4)*exp (-Q)^n) := by
        rw [Real.exp_neg 4]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = μ.real (Icc (cos a^2) 1) * (exp (-4)*exp (-Q)^n) *
          (C*(1+n*Q)*(log (2*(1+n*Q)))^3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right low (by positivity)
      _ = _ := by field_simp
  · convert EdgeKernel.upper_normalized n hQ hs hc hm.le hfield hnorm using 1
    ring
end EdgeWindow
