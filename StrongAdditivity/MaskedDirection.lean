import StrongAdditivity.LogMask
import StrongAdditivity.MixedMoment

/-! # Truncating both members of an intertwiner with the same spectral rule -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {X Y L R : CMatrix A}

theorem logMask_right (t : ℝ) (x y z : A → ℝ) (M : CMatrix A) :
    logMask t x y M * realDiag z = logMask t x y (M * realDiag z) := by
  ext i j
  simp only [logMask,realDiag,Matrix.mul_diagonal,Matrix.of_apply]
  split <;> simp [mul_assoc]

theorem logMask_left (t : ℝ) (x y z : A → ℝ) (M : CMatrix A) :
    realDiag z * logMask t x y M = logMask t x y (realDiag z * M) := by
  ext i j
  simp only [logMask,realDiag,Matrix.diagonal_mul,Matrix.of_apply]
  split <;> simp [mul_left_comm]

namespace SquareFrame

variable (F : SquareFrame Y) (G : SquareFrame X) (t : ℝ)

def cutL (M : CMatrix A) := unmixed F.U G.U (logMask t F.logs G.logs (mixed F.U G.U M))
def cutR (M : CMatrix A) := unmixed F.V G.V (logMask t F.logs G.logs (mixed F.V G.V M))

theorem cutL_norm (ht : 0 < t) (M : CMatrix A) : ‖F.cutL G t M‖ ≤ 9*t*‖M‖ := by
  rw [cutL,unmixed_norm]
  exact (logMask_norm _ _ _ ht).trans_eq (by rw [mixed_norm])

theorem cutR_norm (ht : 0 < t) (M : CMatrix A) : ‖F.cutR G t M‖ ≤ 9*t*‖M‖ := by
  rw [cutR,unmixed_norm]
  exact (logMask_norm _ _ _ ht).trans_eq (by rw [mixed_norm])

theorem cutL_map (L : CMatrix A) :
    mixed F.U G.V (F.cutL G t L * X) = logMask t F.logs G.logs (mixed F.U G.V (L * X)) := by
  rw [mixed_mul F.U G.U G.V,mixed_mul F.U G.U G.V L,cutL,mixed_unmixed,G.diag,
    logMask_right]

theorem cutR_map (R : CMatrix A) :
    mixed F.U G.V (Y * F.cutR G t R) = logMask t F.logs G.logs (mixed F.U G.V (Y * R)) := by
  rw [mixed_mul F.U F.V G.V,mixed_mul F.U F.V G.V Y R,cutR,mixed_unmixed,F.diag,
    logMask_left]

theorem cut_map (he : L * X = Y * R) : F.cutL G t L * X = Y * F.cutR G t R := by
  apply mixed_inj F.U G.V
  rw [cutL_map,cutR_map,he]

end SquareFrame
end StrongAdditivity
