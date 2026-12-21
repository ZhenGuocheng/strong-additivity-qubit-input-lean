import StrongAdditivity.HalfPower
import StrongAdditivity.PowerBlend
import StrongAdditivity.CommutatorTrace
import StrongAdditivity.PairCoordinates

/-! # Bound on the commutator weighted by a complementary matrix power -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Set
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A] {X : CMatrix A} {t : ℝ}

theorem blend_diag (a : A → ℝ) (ha : ∀ i, 0 < a i) (M : CMatrix A)
    (ht : t ∈ Icc (0:ℝ) 1) :
    hsSq (commMat (realDiag (fun i => a i ^ t)) M * realDiag (fun i => a i ^ (1-t))) ≤
      hsSq (commMat (realDiag a) M) := by
  rw [hsSq_sum,hsSq_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [show realDiag (fun i => a i ^ (1-t)) =
    Matrix.diagonal (fun i => ((a i ^ (1-t) : ℝ) : ℂ)) from rfl,
    Matrix.mul_diagonal,commMat_diag,commMat_diag,mul_right_comm,← Complex.ofReal_mul,
    Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_ofReal,
    ← sq,← sq]
  exact mul_le_mul_of_nonneg_right (power_blend (ha i) (ha j) ht) (Complex.normSq_nonneg _)

theorem blend_comm (hx : X.PosDef) (M : CMatrix A) (ht : t ∈ Icc (0:ℝ) 1) :
    HS (commMat (halfPower X t) M * halfPower X (1-t)) ≤
      HS (commMat (CFC.sqrt X) M) := by
  apply le_of_sq_le_sq _ (HS_nonneg _)
  let U := hx.isHermitian.eigenvectorUnitary
  rw [HS_sq,HS_sq,← mixed_sq U U,← mixed_sq U U (commMat (CFC.sqrt X) M),mixed_self,
    mixed_self,inFrame_mul,commMat_frame,commMat_frame,← halfPower_one hx]
  unfold U
  rw [halfPower_diag hx,halfPower_diag hx,halfPower_diag hx]
  simp only [Real.rpow_one]
  exact blend_diag _ (fun i => Real.sqrt_pos.mpr (hx.eigenvalues_pos i)) _ ht

end StrongAdditivity
