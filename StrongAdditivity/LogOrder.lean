import StrongAdditivity.HSProduct
import StrongAdditivity.LogShift

/-! # Logarithmic comparison with a common reference matrix -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]

theorem log_order {X Y : CMatrix A} (hx : X.PosDef) (h : X ≤ Y) :
    cfc Real.log X ≤ cfc Real.log Y :=
  CFC.log_le_log h hx.isStrictlyPositive

theorem log_scale {X : CMatrix A} (hx : X.PosDef) {r : ℝ} (hr : 0 < r) :
    cfc Real.log (r • X) = Real.log r • (1 : CMatrix A) + cfc Real.log X := by
  simpa only [Algebra.algebraMap_eq_smul_one, CFC.log] using CFC.log_smul' X hr hx.isStrictlyPositive

theorem HS_log_order {X H : CMatrix A} (hx : X.PosDef) (hh : H.PosDef)
    {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 1 ≤ b)
    (hl : a • X ≤ H) (hu : H ≤ b • X) (Z : Matrix A B ℂ) :
    HS ((cfc Real.log H - cfc Real.log X) * Z) ≤ (Real.log b - Real.log a) * HS Z := by
  have hla := Real.log_nonpos ha.le ha'
  have hlb := Real.log_nonneg hb
  have h₁ := log_order (hx.smul ha) hl
  have h₂ := log_order hh hu
  rw [log_scale hx ha] at h₁
  rw [log_scale hx (zero_lt_one.trans_le hb)] at h₂
  apply HS_mul_of_le (sub_nonneg.mpr (hla.trans hlb))
  have hself (M : CMatrix A) : (cfc Real.log M).IsHermitian := IsSelfAdjoint.cfc
  apply order_square ((hself H).sub (hself X))
  · rw [← neg_smul]
    exact le_trans (smul_le_smul_of_nonneg_right (by linarith : -(Real.log b - Real.log a) ≤
      Real.log a) zero_le_one) (le_sub_iff_add_le.mpr h₁)
  · exact (sub_le_iff_le_add.mpr h₂).trans (smul_le_smul_of_nonneg_right
      (by linarith : Real.log b ≤ Real.log b - Real.log a) zero_le_one)

theorem log_budget {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    t * (Real.log 4 - Real.log t) ≤ 2 * √t := by
  have h := log_gap_sqrt ht (by norm_num : (0:ℝ) < 4) (ht'.trans (by norm_num))
  rw [show √(4 : ℝ) = 2 by rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)]; norm_num] at h
  have h' : (Real.log 4 - Real.log t) * √t ≤ 2 := by linarith
  nlinarith only [mul_le_mul_of_nonneg_right h' (Real.sqrt_nonneg t),
    congrArg (fun u => u * (Real.log 4 - Real.log t)) (Real.sq_sqrt ht.le)]

end StrongAdditivity
