import StrongAdditivity.SignFactor
import StrongAdditivity.FineMix
import StrongAdditivity.ProbeProducts

/-! # Right Gram matrices as a binary sign mixture -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
open Set
variable {A : Type} [Fintype A] [DecidableEq A] {l : ℝ}

theorem sign_kernel (l : ℝ) :
    signGram l ⊗ₖ (1 : CMatrix A) = signMean (signGram 0 ⊗ₖ (1 : CMatrix A)) l := by
  ext ⟨b,i⟩ ⟨c,j⟩
  rw [signMean,flip_herm]
  cases b <;> cases c <;> simp [flipSign,signGram,realDiag,Complex.real_smul] <;> ring

theorem sign_commute (X : Bool → CMatrix A) :
    labelOp X * flipSign A = flipSign A * labelOp X := by
  ext ⟨b,i⟩ ⟨c,j⟩
  cases b <;> cases c <;> simp [flipSign,labelOp,realDiag]

def signedBlock (l : ℝ) (X : Bool → CMatrix A) :=
  (signFactor l ⊗ₖ (1 : CMatrix A)) * labelOp X

theorem signed_gram (hl : l ∈ Icc (0:ℝ) 1) (X : Bool → CMatrix A) :
    (signedBlock l X)ᴴ * signedBlock l X =
      (labelOp X)ᴴ * (signGram l ⊗ₖ (1 : CMatrix A)) * labelOp X := by
  rw [signedBlock,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (_ ⊗ₖ _)ᴴ,
    conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,sign_factor hl,
    Matrix.one_mul,Matrix.mul_assoc]

theorem signed_mixture (hl : l ∈ Icc (0:ℝ) 1) (X : Bool → CMatrix A) :
    (signedBlock l X)ᴴ * signedBlock l X =
      signMean ((signedBlock 0 X)ᴴ * signedBlock 0 X) l := by
  rw [signed_gram hl,signed_gram ⟨le_rfl,zero_le_one⟩,sign_kernel l,signMean,signMean,
    labelOp_adj,flip_herm]
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  have he (P : CMatrix (Bool × A)) :
      labelOp (fun i => (X i)ᴴ) * (flipSign A * P * flipSign A) * labelOp X =
        flipSign A * (labelOp (fun i => (X i)ᴴ) * P * labelOp X) * flipSign A := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,sign_commute]
    simp only [Matrix.mul_assoc,← sign_commute X]
  rw [he]

end StrongAdditivity.IntegralProbe
