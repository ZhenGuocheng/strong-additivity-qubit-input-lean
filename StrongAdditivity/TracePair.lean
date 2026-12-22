import StrongAdditivity.LoopTrace
import QIT.States.TraceNorm.Variational

/-! # Trace norm bounds by a pair of Hilbert–Schmidt norms -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open IntegralProbe Frequency
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X P Q : CMatrix A} {s t : ℝ}

theorem traceNorm_product (X Y : CMatrix A) :
    traceNorm (X*Y) ≤ HS X * HS Y := by
  obtain ⟨U,h⟩ := traceNorm_variational_exists_unitary_abs_trace (X*Y)
  have he : HS (Y * (U : CMatrix A)) = HS Y := by
    rw [HS_sqrt,HS_sqrt,hsSq,hsSq,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (U : CMatrix A),← Matrix.star_eq_conjTranspose,U.2.2,Matrix.one_mul]
  have hh := hsInner_bound_complex Xᴴ (Y * (U : CMatrix A))
  rw [hsInner,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,HS_adj,he] at hh
  rw [← h]
  exact hh

theorem traceNorm_diff (X Y : CMatrix A) : traceNorm (X-Y) ≤ traceNorm X + traceNorm Y := by
  rw [sub_eq_add_neg,← traceNorm_neg Y]
  exact traceNorm_add_le _ _

theorem traceNorm_comm (X Y : CMatrix A) : traceNorm (commMat X Y) ≤ 2 * HS X * HS Y := by
  apply (traceNorm_diff _ _).trans
  exact (add_le_add (traceNorm_product _ _) (traceNorm_product _ _)).trans_eq (by ring)

end StrongAdditivity
