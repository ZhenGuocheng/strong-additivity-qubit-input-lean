import StrongAdditivity.Pinching

/-! # Positivity and the compressed square inequality for spectral pinching -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {A : Type} [Fintype A] [DecidableEq A] {X Y Z D V : CMatrix A}
    {r b : ℝ}

namespace Pinching
variable (P : Pinching A)

theorem cut_one : P.cut 1 = 1 := by
  apply inFrame_inj P.U
  rw [cut,in_out_frame,inFrame_one]
  ext i j
  by_cases h : i = j <;> simp [binMask,h,Matrix.one_apply]

theorem cut_mul_left (X Y : CMatrix A) : P.cut (P.cut X * Y) = P.cut X * P.cut Y := by
  apply inFrame_inj P.U
  simp only [cut,inFrame_mul,in_out_frame,binMask_left]

theorem cut_idem (X : CMatrix A) : P.cut (P.cut X) = P.cut X := by
  simpa only [P.cut_one,Matrix.one_mul] using P.cut_mul 1 X

theorem cut_smul (r : ℝ) (X : CMatrix A) : P.cut (r • X) = r • P.cut X := by
  apply inFrame_inj P.U
  simp only [cut,inFrame_smul,in_out_frame]
  ext i j
  simp [binMask,Matrix.smul_apply,smul_ite]

theorem cut_mono (h : X ≤ Y) : P.cut X ≤ P.cut Y := by
  apply outFrame_mono
  rw [binMask_sum,binMask_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have he := conj_mono (conj_mono h (P.U : CMatrix A)) (binProj P.label k)
  rw [binProj_adj] at he
  exact he

theorem cut_nonneg (h : 0 ≤ X) : 0 ≤ P.cut X := by
  have he := P.cut_mono h
  have hz := P.cut_sub X X
  rw [sub_self,sub_self] at hz
  rwa [hz] at he

theorem cut_square (X : CMatrix A) :
    (P.cut X)ᴴ * P.cut X ≤ P.cut (Xᴴ * X) := by
  have hh := P.cut_nonneg (posSemidef_conjTranspose_mul_self (X-P.cut X)).nonneg
  rw [Matrix.conjTranspose_sub,← P.cut_adj,Matrix.sub_mul,Matrix.mul_sub,Matrix.mul_sub,
    P.cut_sub,P.cut_sub,P.cut_sub,P.cut_mul Xᴴ X,P.cut_mul_left,P.cut_mul_left,
    P.cut_idem,sub_self,sub_zero,P.cut_adj] at hh
  exact sub_nonneg.mp hh

theorem cut_diag {d : A → ℝ} (h : inFrame P.U X = realDiag d) : P.cut X = X := by
  apply inFrame_inj P.U
  rw [cut,in_out_frame,h]
  ext i j
  by_cases he : i = j <;> simp [binMask,realDiag,he,Matrix.diagonal_apply]

theorem cut_round : P.cut P.round = P.round :=
  P.cut_diag (in_out_frame _ _)

end Pinching

end StrongAdditivity
