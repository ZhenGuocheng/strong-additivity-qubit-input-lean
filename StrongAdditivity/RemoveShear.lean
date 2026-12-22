import StrongAdditivity.ShearBlocks
import StrongAdditivity.ShearTaylor
import StrongAdditivity.ShearGram

/-! # Uniform removal of the two label factors in Hilbert–Schmidt norm -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y D Q : CMatrix (Bool × A)} {r c : ℝ}

theorem right_root_hs (z : Parameter) (X : CMatrix (Bool × A)) :
    HS X ≤ 2 * HS (X * (root z ⊗ₖ (1 : CMatrix A))) := by
  let R := root z ⊗ₖ (1 : CMatrix A)
  have hr : (1/2:ℝ) • (1 : CMatrix (Bool × A)) ≤ R*Rᴴ := by
    unfold R
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,root_gram]
    have hm := tensor_mono_right (show 0 ≤ (1 : CMatrix A) from zero_le_one)
      (correlation_lower z le_rfl)
    rwa [Matrix.smul_kronecker,one_kronecker_one] at hm
  have ht : (1/2:ℝ) * HS X ^ 2 ≤ HS (X*R) ^ 2 := by
    rw [HS_sq,HS_sq,hsSq,hsSq,Matrix.conjTranspose_mul,Matrix.mul_assoc X R,
      ← Matrix.mul_assoc R Rᴴ,← Matrix.mul_assoc X]
    have hp := trace_mono_re (conj_mono' hr X)
    rwa [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,Matrix.trace_smul,Complex.smul_re,
      smul_eq_mul] at hp
  change _ ≤ 2*HS (X*R)
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (HS_nonneg _))
  nlinarith [sq_nonneg (HS (X*R))]

theorem left_shear_hs (X : CMatrix (Bool × A)) (hr : r ∈ Set.Icc (0:ℝ) (1/2)) :
    HS ((1 - r • jump A)*X) ≤ 2 * HS X := by
  apply (HS_mul_left _ _).trans
  apply mul_le_mul_of_nonneg_right _ (HS_nonneg _)
  rw [sub_eq_add_neg,← neg_smul]
  exact unit_shift_norm jump_norm (by rw [abs_neg,abs_of_nonneg hr.1]; linarith [hr.2])

end StrongAdditivity.IntegralProbe
