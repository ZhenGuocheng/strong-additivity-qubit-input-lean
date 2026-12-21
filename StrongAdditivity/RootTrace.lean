import StrongAdditivity.CommutatorTrace
import StrongAdditivity.LogRootBound
import StrongAdditivity.SquareFrame

/-! # A trace bound for the commutator with the square root of a Gram matrix -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A] {X : CMatrix A}

theorem log_root_diag (a : A → ℝ) (ha : ∀ i, 0 < a i) (M : CMatrix A) :
    4 * hsSq (commMat (realDiag a) M) ≤
      ip (commMat (realDiag fun i => a i ^ 2) M)
        (commMat (realDiag fun i => Real.log (a i ^ 2)) M) := by
  rw [hsSq_sum,ip_diag_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [commMat_diag,Complex.normSq_mul,Complex.normSq_ofReal,← sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (log_root_bound (ha i) (ha j)) (Complex.normSq_nonneg _)

def leftRoot (X : CMatrix A) := CFC.sqrt (X * Xᴴ)

theorem root_trace (h : IsUnit X) (M : CMatrix A) :
    4 * hsSq (commMat (leftRoot X) M) ≤ ip X
      ((commMat (logLeft X) M * Mᴴ - Mᴴ * commMat (logLeft X) M) * X) := by
  let F := SquareFrame.ofUnit h
  rw [ip_double,← frame_ip F.U,← mixed_sq F.U F.U,mixed_self,commMat_frame,
    commMat_frame,commMat_frame,leftRoot,F.rootL,F.gramL,
    show inFrame F.U (logLeft X) = realDiag F.logs from F.left]
  exact log_root_diag F.x F.pos _

end StrongAdditivity
