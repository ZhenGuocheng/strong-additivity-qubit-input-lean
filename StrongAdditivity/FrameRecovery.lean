import StrongAdditivity.FrameMiddle
import StrongAdditivity.FrameDecoder

/-! # Restriction to the two ranges and the cancellation used in the moment estimate -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace CoefficientFrame
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {a : ℝ}
variable [Fintype F] [DecidableEq F]
    {P : Matrix B (Σ i, A i) ℂ} {Q : Matrix E (Σ i, A i) ℂ}
    {Δ Γ : ∀ i, CMatrix (A i)} {Y Z : I → CMatrix F}

def assemble (P : Matrix B (Σ i, A i) ℂ) (Q : Matrix E (Σ i, A i) ℂ)
    (M : CMatrix ((Σ i, A i) × F)) :=
  (P ⊗ₖ (1:CMatrix F)) * M * (Q ⊗ₖ (1:CMatrix F))ᴴ

def compress (P : Matrix B (Σ i, A i) ℂ) (Q : Matrix E (Σ i, A i) ℂ)
    (V : Matrix (B × F) (E × F) ℂ) :=
  (decoder P ⊗ₖ (1:CMatrix F)) * V * (decoder Q ⊗ₖ (1:CMatrix F))ᴴ

theorem compress_assemble (ha : 0 < a) (hp : a • (1:CMatrix (Σ i, A i)) ≤ Pᴴ * P)
    (hq : a • (1:CMatrix (Σ i, A i)) ≤ Qᴴ * Q) (M : CMatrix ((Σ i, A i) × F)) :
    compress P Q (assemble P Q M) = M := by
  rw [compress,assemble,← Matrix.mul_assoc,← Matrix.mul_assoc,decode_copies ha hp,
    Matrix.one_mul,Matrix.mul_assoc,decode_adjoint ha hq,Matrix.mul_one]

theorem inverse_compressed (ha : 0 < a) (hp : a • (1:CMatrix (Σ i, A i)) ≤ Pᴴ * P)
    (hq : a • (1:CMatrix (Σ i, A i)) ≤ Qᴴ * Q) (hc : ∀ i, Γ i * Δ i = 1)
    (hx : ∀ i, Z i * Y i = 1) :
    middle Γ Z * compress P Q (assemble P Q (middle Δ Y)) = 1 := by
  rw [compress_assemble ha hp hq]
  exact middle_inverse _ _ _ _ hc hx

def inverseOnRanges (P : Matrix B (Σ i, A i) ℂ) (Q : Matrix E (Σ i, A i) ℂ)
    (M : CMatrix ((Σ i, A i) × F)) :=
  (decoder Q ⊗ₖ (1:CMatrix F))ᴴ * M * (decoder P ⊗ₖ (1:CMatrix F))

theorem cancellation (ha : 0 < a) (hp : a • (1:CMatrix (Σ i, A i)) ≤ Pᴴ * P)
    (Q : Matrix E (Σ i, A i) ℂ) (hc : ∀ i, Γ i * Δ i = 1)
    (hx : ∀ i, Z i * Y i = 1) (W : I → CMatrix F) :
    inverseOnRanges P Q (middle Γ Z) *
        assemble P Q (middle Δ (fun i => Y i * W i)) =
      (decoder Q ⊗ₖ (1:CMatrix F))ᴴ * middle (A := A) (fun _ => 1) W *
        (Q ⊗ₖ (1:CMatrix F))ᴴ := by
  have he : middle Γ Z * middle Δ (fun i => Y i * W i) =
      middle (A := A) (fun _ => 1) W := by
    rw [middle_mul,show (fun i => Γ i * Δ i) = fun _ => 1 from funext hc]
    simp only [← Matrix.mul_assoc,hx,Matrix.one_mul]
  rw [inverseOnRanges,assemble,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (decoder P ⊗ₖ _) (P ⊗ₖ _),decode_copies ha hp,
    Matrix.mul_one,Matrix.mul_assoc _ (middle Γ Z) (middle Δ _),he]

end CoefficientFrame

end StrongAdditivity
