import StrongAdditivity.PinchOrder

/-! # Division by the scalar weight within each nonempty block -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {A : Type} [Fintype A] [DecidableEq A] {X Y Z D V : CMatrix A}
    {r b : ℝ}

namespace Pinching
variable (P : Pinching A)

def inverse := outFrame P.U (realDiag fun i => (P.value (P.label i))⁻¹)

theorem inverse_adj : P.inverseᴴ = P.inverse := by
  apply inFrame_inj P.U
  rw [inFrame_adjoint,inverse,in_out_frame,realDiag_adjoint]

theorem cut_inverse : P.cut P.inverse = P.inverse :=
  P.cut_diag (in_out_frame _ _)

theorem inverse_round (h : ∀ k, 0 < P.value k) : P.inverse * P.round = 1 := by
  apply inFrame_inj P.U
  rw [inFrame_mul,round,inverse,in_out_frame,in_out_frame,realDiag_mul,inFrame_one,
    ← realDiag_one A]
  exact congrArg realDiag (funext fun _ => inv_mul_cancel₀ (h _).ne')

theorem round_inverse (h : ∀ k, 0 < P.value k) : P.round * P.inverse = 1 := by
  have he := congrArg Matrix.conjTranspose (P.inverse_round h)
  rwa [Matrix.conjTranspose_mul,round_adj,inverse_adj,Matrix.conjTranspose_one] at he

theorem inverse_comm (X : CMatrix A) : P.inverse * P.cut X = P.cut X * P.inverse := by
  apply inFrame_inj P.U
  rw [inFrame_mul,inFrame_mul,inverse,cut,in_out_frame,in_out_frame]
  exact binMask_diag _ (fun k => (P.value k)⁻¹) _

def scaled (X : CMatrix A) := P.inverse * P.cut X

theorem scaled_self (h : X.IsHermitian) : (P.scaled X).IsHermitian := by
  rw [Matrix.IsHermitian,scaled,Matrix.conjTranspose_mul,inverse_adj,← cut_adj,h.eq,
    inverse_comm]

theorem cut_scaled (X : CMatrix A) : P.cut (P.scaled X) = P.scaled X := by
  rw [scaled,P.cut_mul,P.cut_inverse]

theorem round_scaled (hp : ∀ k, 0 < P.value k) (X : CMatrix A) :
    P.round * P.scaled X = P.cut X := by
  rw [scaled,← mul_assoc,P.round_inverse hp,Matrix.one_mul]

theorem scaled_round (hp : ∀ k, 0 < P.value k) (X : CMatrix A) :
    P.scaled X * P.round = P.cut X := by
  rw [scaled,P.inverse_comm,Matrix.mul_assoc,P.inverse_round hp,Matrix.mul_one]

theorem scaled_norm (hp : ∀ k, 0 < P.value k) (hb : 0 ≤ b)
    (h : Xᴴ*X ≤ b • (P.round*P.round)) :
    ‖P.scaled X‖ ≤ √b := by
  have he := (P.cut_square X).trans (P.cut_mono h)
  have hf : P.cut (P.round * P.round) = P.round * P.round := by
    have hh := P.cut_mul P.round P.round
    rwa [P.cut_round] at hh
  rw [P.cut_smul,hf] at he
  have hh := conj_mono he P.inverse
  rw [P.inverse_adj,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc P.inverse P.round,
    P.inverse_round hp,Matrix.one_mul,P.round_inverse hp] at hh
  apply gram_norm_le hb
  rw [scaled,P.inverse_comm,Matrix.conjTranspose_mul,P.inverse_adj]
  simpa only [Matrix.mul_assoc] using hh

end Pinching

end StrongAdditivity
