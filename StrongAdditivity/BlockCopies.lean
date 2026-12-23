import StrongAdditivity.StackedBlocks
import StrongAdditivity.BlockVariation

/-! # Direct sums with fixed coefficient multiplicity -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  {K : I → Matrix B E ℂ} {q : I → ℝ} {t : ℝ}

def copies (B : Type) [DecidableEq B] (Y : I → Matrix D F ℂ) :=
  blockDiagonal fun i => (1 : CMatrix B) ⊗ₖ Y i

variable (B)

omit [DecidableEq F] in
theorem gamma_copies (Y : I → Matrix D F ℂ) :
    gamma (copies B Y) = copies B (fun i => gamma (Y i)) := by
  have he (i : I) : ((1:CMatrix B) ⊗ₖ Y i) * ((1:CMatrix B) ⊗ₖ Y i)ᴴ =
      (1:CMatrix B) ⊗ₖ (Y i * (Y i)ᴴ) := by
    rw [conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  have hh (i : I) := (posSemidef_self_mul_conjTranspose ((1:CMatrix B) ⊗ₖ Y i)).isHermitian
  rw [gamma,copies,blockDiagonal_conjTranspose,← blockDiagonal_mul,cfc_blocks _ hh,
    ← blockDiagonal_mul,copies]
  congr 1
  funext i
  rw [he,cfc_tensor_one_left B (posSemidef_self_mul_conjTranspose _).isHermitian,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,gamma]

omit [DecidableEq D] [DecidableEq F] in
theorem copies_sq (Y : I → Matrix D F ℂ) :
    HS (copies B Y) ^ 2 = (Fintype.card B:ℝ) * tupleMass Y := by
  rw [HS_sq,hsSq,copies,blockDiagonal_conjTranspose,← blockDiagonal_mul,trace_blockDiagonal,
    Complex.re_sum,tupleMass_eq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.trace_kronecker,HS_sq,hsSq]
  simp [Complex.mul_re]

omit [Fintype B] [Fintype I] [Fintype D] [Fintype F] [DecidableEq D] [DecidableEq F] in
theorem copies_step (Y Z : I → Matrix D F ℂ) (t : ℝ) :
    copies B (stepBlocks Y Z t) = copies B Y + t • copies B Z := by
  unfold copies
  rw [← blockDiagonal_smul,← blockDiagonal_add]
  congr 1
  funext i
  simp only [stepBlocks,Pi.add_apply,Pi.smul_apply,Matrix.kronecker_add,Matrix.kronecker_smul]

end StrongAdditivity.Imaginary
