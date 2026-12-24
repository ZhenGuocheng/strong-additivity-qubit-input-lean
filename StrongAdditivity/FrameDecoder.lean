import StrongAdditivity.FrameGram
import StrongAdditivity.PhaseGram
import StrongAdditivity.ParallelSum

/-! # Left inverses on the coefficient ranges and their norm bounds -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace CoefficientFrame
open scoped Kronecker MatrixOrder ComplexOrder

variable {B E F : Type} [Fintype B] [Fintype E] [DecidableEq E]
    {T : Matrix B E ℂ} {a : ℝ}

def decoder (T : Matrix B E ℂ) := (Tᴴ * T)⁻¹ * Tᴴ

theorem decode (ha : 0 < a) (ht : a • (1:CMatrix E) ≤ Tᴴ * T) :
    decoder T * T = 1 := by
  rw [decoder,Matrix.mul_assoc,pd_inv_mul (pd_of_lower ha ht)]

theorem decoder_bound (ha : 0 < a) (ht : a • (1:CMatrix E) ≤ Tᴴ * T) :
    decoder T * (decoder T)ᴴ ≤ a⁻¹ • (1:CMatrix E) := by
  have hp := pd_of_lower ha ht
  have he : decoder T * (decoder T)ᴴ = (Tᴴ * T)⁻¹ := by
    conv_lhs => rhs; rw [decoder,Matrix.conjTranspose_mul,hp.inv.isHermitian.eq,
      Matrix.conjTranspose_conjTranspose]
    rw [← Matrix.mul_assoc,decode ha ht,Matrix.one_mul]
  rw [he]
  have h := pd_inv_antitone (Matrix.PosDef.one.smul ha) hp ht
  simpa [pd_inv_smul Matrix.PosDef.one ha] using h

theorem decode_copies (ha : 0 < a) (ht : a • (1:CMatrix E) ≤ Tᴴ * T)
    (F : Type) [Fintype F] [DecidableEq F] :
    (decoder T ⊗ₖ (1:CMatrix F)) * (T ⊗ₖ (1:CMatrix F)) = 1 := by
  rw [← Matrix.mul_kronecker_mul,decode ha ht,Matrix.one_mul,Matrix.one_kronecker_one]

theorem decode_adjoint (ha : 0 < a) (ht : a • (1:CMatrix E) ≤ Tᴴ * T)
    (F : Type) [Fintype F] [DecidableEq F] :
    (T ⊗ₖ (1:CMatrix F))ᴴ * (decoder T ⊗ₖ (1:CMatrix F))ᴴ = 1 := by
  rw [← Matrix.conjTranspose_mul,decode_copies ha ht,Matrix.conjTranspose_one]

end CoefficientFrame

end StrongAdditivity
