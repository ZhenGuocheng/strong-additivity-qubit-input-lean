import StrongAdditivity.PinchOrder

/-! # Orthogonality and contraction for the diagonal blocks -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {A : Type} [Fintype A] [DecidableEq A] {X Y Z D V : CMatrix A}
    {r b : ℝ}

namespace Pinching
variable (P : Pinching A)

theorem cut_trace (X : CMatrix A) : (P.cut X).trace = X.trace := by
  rw [← inFrame_trace P.U (P.cut X),cut,in_out_frame,← inFrame_trace P.U X]
  simp [Matrix.trace,Matrix.diag_apply,binMask]

theorem cut_orthogonal (X : CMatrix A) : hsInner (X - P.cut X) (P.cut X) = 0 := by
  rw [hsInner,← P.cut_trace,P.cut_mul, P.cut_adj,P.cut_sub,P.cut_idem,sub_self,
    Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.trace_zero]

theorem cut_pythagoras (X : CMatrix A) : HS (X-P.cut X)^2 = HS X^2 - HS (P.cut X)^2 := by
  have he : ip X (P.cut X) = HS (P.cut X)^2 := by
    have he : hsInner X (P.cut X) - hsInner (P.cut X) (P.cut X) = 0 := by
      simpa only [hsInner,Matrix.conjTranspose_sub,Matrix.sub_mul,Matrix.trace_sub] using
        P.cut_orthogonal X
    rw [← ip_self,ip,ip,sub_eq_zero.mp he]
  have h₀ : ip (X-P.cut X) (P.cut X) = 0 := by rw [ip,P.cut_orthogonal]; rfl
  rw [← ip_self,ip_sub,h₀,sub_zero,ip_comm _ X,ip_sub,ip_self,he]

theorem cut_weighted (h : P.cut D = D) (X : CMatrix A) :
    P.cut (X*D) = P.cut X * D := by
  simpa only [h] using P.cut_mul X D

theorem cut_along (h : P.cut D = D) (X : CMatrix A) :
    P.cut (D*X) = D * P.cut X := by
  simpa only [h] using P.cut_mul_left D X

theorem contraction (hu : Xᴴ * X = 1) : 0 ≤ 1 - (P.cut X)ᴴ * P.cut X := by
  have he := P.cut_square X
  rw [hu,P.cut_one] at he
  exact sub_nonneg.mpr he

end Pinching

end StrongAdditivity
