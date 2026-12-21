import StrongAdditivity.BinAlgebra
import StrongAdditivity.PhaseComm
import StrongAdditivity.RepairFixedPoint
import StrongAdditivity.Polar

/-! # Rounding one observable and pinching the remaining matrices in its eigenbasis -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped Matrix.Norms.L2Operator

structure Pinching (A : Type) [Fintype A] [DecidableEq A] where
  U : BasisU A
  label : A → ℤ
  value : ℤ → ℝ

namespace Pinching
variable {A : Type} [Fintype A] [DecidableEq A] (P : Pinching A) (X Y : CMatrix A)

def round := outFrame P.U (realDiag fun i => P.value (P.label i))

def cut := outFrame P.U (binMask P.label P.label (inFrame P.U X))

theorem round_adj : P.roundᴴ = P.round := by
  apply inFrame_inj P.U
  rw [inFrame_adjoint,round,in_out_frame,realDiag_adjoint]

theorem cut_adj : P.cut Xᴴ = (P.cut X)ᴴ := by
  apply inFrame_inj P.U
  simp only [cut,inFrame_adjoint,in_out_frame,binMask_adj]

theorem cut_sub : P.cut (X-Y) = P.cut X - P.cut Y := by
  apply inFrame_inj P.U
  simp only [cut,inFrame_sub,in_out_frame,binMask_sub]

theorem cut_norm : ‖P.cut X‖ ≤ ‖X‖ := by
  rw [cut,norm_outFrame]
  exact (binMask_norm _ _ _).trans_eq (norm_inFrame _ _)

theorem cut_hs : HS (P.cut X) ≤ HS X := by
  have he (M : CMatrix A) : HS (inFrame P.U M) = HS M := by rw [HS_sqrt,hsSq_frame,← HS_sqrt]
  rw [← he (P.cut X),cut,in_out_frame]
  exact (binMask_hs _ _).trans_eq (he X)

theorem cut_mul : P.cut (X * P.cut Y) = P.cut X * P.cut Y := by
  apply inFrame_inj P.U
  simp only [cut,inFrame_mul,in_out_frame,binMask_right]

theorem round_comm : P.round * P.cut X = P.cut X * P.round := by
  apply inFrame_inj P.U
  simp only [cut,round,inFrame_mul,in_out_frame,binMask_diag]

variable {X Y}

theorem preserve (hx : P.cut X = X) (h : X * Y = Y * X) :
    X * P.cut Y = P.cut Y * X := by
  have he := congrArg (inFrame P.U) hx
  rw [cut,in_out_frame] at he
  apply inFrame_inj P.U
  rw [inFrame_mul,inFrame_mul,cut,in_out_frame]
  exact binMask_comm _ he (by rw [← inFrame_mul,← inFrame_mul,h])

end Pinching
end StrongAdditivity
