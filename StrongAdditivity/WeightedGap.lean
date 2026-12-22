import StrongAdditivity.LogEnergy
import StrongAdditivity.RootRatio

/-! # Left and right weighted log-gap estimates for the closing unitary -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Frequency MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A} {U : BasisU A}
    {d : A → ℝ} {t b : ℝ}
variable {r : A → ℝ} {H : CMatrix A}

theorem comm_sq_frame (U : BasisU A) (X : CMatrix A)
    (he : inFrame U H = realDiag d) :
    HS (commMat H X)^2 =
      ∑ i, ∑ j, (d i-d j)^2 * Complex.normSq (inFrame U X i j) := by
  rw [← ip_self,← frame_ip U,commMat_frame,he,ip_diag_comm]
  simp only [sq]

theorem logEnergy_right (hr : ∀ i, 0 < r i)
    (he : inFrame U H = realDiag (fun i => √(r i))) (X : CMatrix A) :
    logEnergy U (fun i => Real.log (r i)) (X * H) ≤ 16 * HS (commMat H X)^2 := by
  rw [comm_sq_frame U X he]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [inFrame_mul,he,realDiag,Matrix.mul_diagonal,Complex.normSq_mul,
    Complex.normSq_ofReal,Real.mul_self_sqrt (hr j).le,mul_comm (Complex.normSq _),
    ← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weighted_gap_right (hr i) (hr j)) (Complex.normSq_nonneg _)

theorem logEnergy_left (hr : ∀ i, 0 < r i)
    (he : inFrame U H = realDiag (fun i => √(r i))) (X : CMatrix A) :
    logEnergy U (fun i => Real.log (r i)) (H * X) ≤ 16 * HS (commMat H X)^2 := by
  rw [comm_sq_frame U X he]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [inFrame_mul,he,realDiag,Matrix.diagonal_mul,Complex.normSq_mul,
    Complex.normSq_ofReal,Real.mul_self_sqrt (hr i).le,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (weighted_gap_left (hr i) (hr j)) (Complex.normSq_nonneg _)

end StrongAdditivity
