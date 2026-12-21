import StrongAdditivity.LogFrequency
import StrongAdditivity.RelativeGradient

/-! # A relative logarithm acting on a small direction -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    {V Z : Matrix A B ℂ} {r t : ℝ} {P : CMatrix A}

theorem relative_shift {H : CMatrix A} (hh : H.PosDef) (hv : V * Vᴴ ≤ H)
    (hr : 0 ≤ r) (hz : Z * Zᴴ ≤ r • (V * Vᴴ)) :
    hsSq ((cfc Real.log H - logLeft V) * Z) ≤ r * (H - V * Vᴴ).trace.re := by
  rw [hsSq_left]
  have h := trPair_mono (posSemidef_conjTranspose_mul_self (cfc Real.log H - logLeft V)).nonneg hz
  rw [trPair_smul] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (log_shift_trace hh (posSemidef_self_mul_conjTranspose V) hv) hr)

theorem centered_direction (hp : P.PosDef) (hv : V * Vᴴ ≤ P) (hr : 0 ≤ r)
    (hz : Z * Zᴴ ≤ r • (V * Vᴴ)) (ht : 0 < t) (ht' : t ≤ 1) (he : HS Z ≤ t) :
    HS ((logLeft V - cfc Real.log P) * Z) ≤ (2 + r + P.trace.re) * √t := by
  let H := V * Vᴴ + (3*t) • P
  have hp₀ := hp.posSemidef.nonneg
  have hV := posSemidef_self_mul_conjTranspose V
  have hp' : 0 ≤ P.trace.re := hp.posSemidef.trace_nonneg.1
  have hh : H.PosDef := PosDef.posSemidef_add hV (hp.smul (by positivity : 0 < 3*t))
  have h₁ : t • P ≤ H := le_add_of_nonneg_of_le hV.nonneg
    (smul_le_smul_of_nonneg_right (by linarith) hp₀)
  have h₂ : H ≤ (4 : ℝ) • P := by
    rw [show (4:ℝ) = 1+3 by norm_num, add_smul, one_smul]
    exact add_le_add hv (smul_le_smul_of_nonneg_right (by linarith) hp₀)
  have h₃ : HS ((cfc Real.log H - cfc Real.log P) * Z) ≤ 2 * √t := by
    apply (HS_log_order hp hh ht ht' (by norm_num) h₁ h₂ Z).trans
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right he (sub_nonneg.mpr
      (Real.log_le_log ht (by linarith)))).trans (log_budget ht ht')
  have h₄ : HS ((cfc Real.log H - logLeft V) * Z) ≤ (r + P.trace.re) * √t := by
    have hd := relative_shift hh
      (le_add_of_nonneg_right (smul_nonneg (by positivity : 0 ≤ 3*t) hp₀)) hr hz
    rw [show H - V * Vᴴ = (3*t) • P from add_sub_cancel_left _ _,
      Matrix.trace_smul,Complex.smul_re,smul_eq_mul] at hd
    apply le_of_sq_le_sq _ (mul_nonneg (add_nonneg hr hp') (Real.sqrt_nonneg _))
    rw [HS_sq,mul_pow,Real.sq_sqrt ht.le]
    apply hd.trans
    have h : 3*r*P.trace.re ≤ (r+P.trace.re)^2 := by nlinarith [sq_nonneg (r-P.trace.re)]
    linarith only [mul_le_mul_of_nonneg_right h ht.le]
  rw [show logLeft V - cfc Real.log P =
    (cfc Real.log H - cfc Real.log P) - (cfc Real.log H - logLeft V) by abel, Matrix.sub_mul]
  exact (HS_sub _ _).trans ((add_le_add h₃ h₄).trans_eq (by ring))

end StrongAdditivity
