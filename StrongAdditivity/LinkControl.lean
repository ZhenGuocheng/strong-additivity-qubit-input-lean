import StrongAdditivity.RepairLift
import StrongAdditivity.LogOrder

/-! # Comparing the two weights at a vertex -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A] {t : ℝ}

omit [DecidableEq A] in
theorem gram_transfer {Y Z : CMatrix A} (ht : 0 < t)
    (h : t • (Y * Yᴴ) ≤ Z * Zᴴ) (M : CMatrix A) :
    HS (M * Y) ≤ √(t⁻¹) * HS (M * Z) := by
  have he := trace_mono_re (conj_mono' h M)
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,Complex.real_smul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Matrix.mul_assoc] at he
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (HS_nonneg _))
  rw [mul_pow,Real.sq_sqrt (inv_nonneg.mpr ht.le),HS_sq,HS_sq,← div_eq_inv_mul,
    le_div_iff₀' ht,hsSq,hsSq]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  exact he

omit [DecidableEq A] in
theorem inv_dominate {X H : CMatrix A} (ht : 0 < t) (h : t • X ≤ H) :
    X ≤ t⁻¹ • H := by
  simpa only [inv_smul_smul₀ ht.ne'] using smul_le_smul_of_nonneg_left h (inv_nonneg.mpr ht.le)

theorem link_log_bound {X H : CMatrix A} (hx : X.PosDef) (hh : 0 ≤ H)
    (ht : 0 < t) (h : t • H ≤ X) (Z : CMatrix A) :
    HS ((cfc Real.log (X + H) - cfc Real.log X) * Z) ≤ t⁻¹ * HS Z := by
  have hh' := hx.add_posSemidef (nonneg_iff_posSemidef.mp hh)
  have hu : X + H ≤ (1 + t⁻¹) • X := by
    rw [add_smul,one_smul]
    exact add_le_add le_rfl (inv_dominate ht h)
  refine (HS_log_order hx hh' zero_lt_one le_rfl
    (le_add_of_nonneg_right (inv_nonneg.mpr ht.le)) (by rwa [one_smul,le_add_iff_nonneg_right]) hu Z).trans ?_
  apply mul_le_mul_of_nonneg_right _ (HS_nonneg _)
  rw [Real.log_one,sub_zero]
  linarith only [Real.log_le_sub_one_of_pos (show 0 < 1 + t⁻¹ by positivity)]

end StrongAdditivity
