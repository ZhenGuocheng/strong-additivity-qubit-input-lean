import StrongAdditivity.TracePair
import StrongAdditivity.LogEnergy
import StrongAdditivity.RootRatio

/-! # Factoring the root commutator through the relative gap -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Frequency MeasureTheory Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A} {U : BasisU A}
    {d : A → ℝ} {t b : ℝ}
variable {r : A → ℝ} {H : CMatrix A}

def relativeGap (U : BasisU A) (r : A → ℝ) (X : CMatrix A) :=
  outFrame U (Matrix.of fun i j => (rootRatio (r i) (r j) : ℂ) * inFrame U X i j)

theorem factor_gap (hr : ∀ i, 0 < r i)
    (he : inFrame U H = realDiag (fun i => √(r i))) (X : CMatrix A) :
    commMat H X = H * relativeGap U r X + relativeGap U r X * H := by
  apply_fun inFrame U
  · rw [commMat_frame,inFrame_add,inFrame_mul,inFrame_mul,relativeGap,in_out_frame,he]
    ext i j
    rw [commMat_diag,Matrix.add_apply,realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,
      Matrix.of_apply,mul_comm _ ((√(r j) : ℝ) : ℂ),← add_mul,← mul_assoc,
      ← Complex.ofReal_add,← Complex.ofReal_mul,rootRatio,
      mul_div_cancel₀ _ (by have := hr i; have := hr j; positivity)]
  · exact Function.LeftInverse.injective (g := outFrame U) (out_in_frame U)

theorem gap_hs (hr : ∀ i, 0 < r i) (U : BasisU A) (X : CMatrix A) :
    HS (relativeGap U r X)^2 ≤ logEnergy U (fun i => Real.log (r i)) X := by
  rw [← ip_self,← frame_ip U,ip_self,HS_sq,hsSq_sum,relativeGap,in_out_frame]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.of_apply,Complex.normSq_mul,Complex.normSq_ofReal,← sq]
  exact mul_le_mul_of_nonneg_right (rootRatio_gap (hr i) (hr j)) (Complex.normSq_nonneg _)

theorem gap_trace (hr : ∀ i, 0 < r i)
    (he : inFrame U H = realDiag (fun i => √(r i))) (X : CMatrix A) :
    traceNorm (commMat H X) ≤ 2 * HS H * √(logEnergy U (fun i => Real.log (r i)) X) := by
  rw [factor_gap hr he]
  apply (traceNorm_add_le _ _).trans
  apply (add_le_add (traceNorm_product _ _) (traceNorm_product _ _)).trans
  rw [mul_comm (HS (relativeGap _ _ _)),← two_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (gap_hs hr U X))
    (mul_nonneg (by norm_num) (HS_nonneg _))

end StrongAdditivity
