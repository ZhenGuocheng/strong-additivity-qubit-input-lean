import StrongAdditivity.ScaledStack
import StrongAdditivity.BlockCopies

/-! # Factorization of the block map through a direct sum -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  {K : I → Matrix B E ℂ} {q : I → ℝ} {t : ℝ}

def leftFactor (I B D : Type) [Fintype I] [DecidableEq B] [DecidableEq D] :=
  scaledStack fun _ : I => (1:CMatrix (B × D))

def rightFactor (K : I → Matrix B E ℂ) (F : Type) [DecidableEq F] :=
  scaledStack fun i => (K i)ᴴ ⊗ₖ (1:CMatrix F)

variable [Nonempty I]

theorem left_contraction (I B D : Type) [Fintype I] [Nonempty I] [DecidableEq I]
    [Fintype B] [DecidableEq B] [Fintype D] [DecidableEq D] :
    (leftFactor I B D)ᴴ * leftFactor I B D ≤ 1 :=
  scaledStack_contraction _ (by simp)

theorem right_contraction (F : Type) [Fintype F] [DecidableEq F]
    (hk : OrthogonalMap K q) (hq : ∀ i, q i ≤ 1) :
    (rightFactor K F)ᴴ * rightFactor K F ≤ 1 := by
  exact scaledStack_contraction _ (fun i => coefficient_contraction _ ((hk.weight i).trans_le (hq i)))

omit [Fintype E] [DecidableEq E] in
theorem factorization (K : I → Matrix B E ℂ) (Y : I → Matrix D F ℂ) :
    combine K Y = (Fintype.card I:ℝ) •
      (leftFactor I B D * copies B Y * (rightFactor K F)ᴴ) := by
  have hp : 0 < (Fintype.card I:ℝ) := by positivity
  rw [leftFactor,rightFactor,scaledStack,scaledStack,conjTranspose_smul,star_trivial,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul _ _ (_ * _),← sq,inv_pow,
    Real.sq_sqrt hp.le,smul_smul,mul_inv_cancel₀ hp.ne',one_smul,copies,stack_block,
    stack_product,combine_tensor]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.one_mul,conjTranspose_kronecker,conjTranspose_one,conjTranspose_conjTranspose,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

end StrongAdditivity.Imaginary
