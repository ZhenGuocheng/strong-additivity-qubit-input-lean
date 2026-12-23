import StrongAdditivity.StackedBlocks
import StrongAdditivity.InverseCompression
import StrongAdditivity.BlockOrder

/-! # Contractions from bounded coefficient factors -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {A B I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype I] [DecidableEq I]

def scaledStack (P : I → Matrix A B ℂ) := (√(Fintype.card I:ℝ))⁻¹ • stack P

omit [Fintype A] [DecidableEq B] [DecidableEq I] in
theorem stack_bound (P : I → Matrix A B ℂ) (h : ∀ i, P i * (P i)ᴴ ≤ 1) :
    stack P * (stack P)ᴴ ≤ (Fintype.card I : ℝ) • (1:CMatrix A) := by
  rw [stack_product]
  apply le_trans (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i))
  rw [Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

theorem scaledStack_contraction [Nonempty I] (P : I → Matrix A B ℂ)
    (h : ∀ i, P i * (P i)ᴴ ≤ 1) :
    (scaledStack P)ᴴ * scaledStack P ≤ 1 := by
  let L := scaledStack P
  have hu : L*Lᴴ ≤ 1 := by
    have hp : 0 < (Fintype.card I:ℝ) := by positivity
    unfold L scaledStack
    rw [conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,smul_smul,← sq,
      inv_pow,Real.sq_sqrt hp.le]
    apply (smul_le_smul_of_nonneg_left (stack_bound P h) (inv_nonneg.mpr hp.le)).trans
    rw [smul_smul,inv_mul_cancel₀ hp.ne',one_smul]
  apply le_one_of_sq (posSemidef_conjTranspose_mul_self L).isHermitian
  simpa only [Matrix.mul_assoc,Matrix.one_mul] using conj_mono hu L

omit [DecidableEq B] in
theorem coefficient_contraction {E F : Type} [Fintype E] [DecidableEq E]
    [Fintype F] [DecidableEq F] (K : Matrix B E ℂ) (h : hsSq K ≤ 1) :
    (Kᴴ ⊗ₖ (1:CMatrix F)) * (Kᴴ ⊗ₖ (1:CMatrix F))ᴴ ≤ 1 := by
  have hb : hsSq Kᴴ ≤ 1 := by rwa [hsSq,conjTranspose_conjTranspose,Matrix.trace_mul_comm]
  have hu := (gram_trace_bound Kᴴ).trans
    ((smul_le_smul_of_nonneg_right hb zero_le_one).trans_eq (one_smul _ _))
  have ht := tensor_mono_right (P := (1:CMatrix F)) zero_le_one hu
  rw [conjTranspose_kronecker,conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.mul_one]
  simpa using ht

end StrongAdditivity.Imaginary
