import StrongAdditivity.FrequencyScalar
import StrongAdditivity.HilbertSchmidt

/-! # Hermitian dilation and its upper right corner -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

omit [DecidableEq A] [DecidableEq B] in
def dilate (M : Matrix A B ℂ) : CMatrix (A ⊕ B) := fromBlocks 0 M Mᴴ 0

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem dilate_herm (M : Matrix A B ℂ) : (dilate M).IsHermitian := by
  rw [Matrix.IsHermitian,dilate,fromBlocks_conjTranspose]
  simp

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem dilate_sub (M N : Matrix A B ℂ) : dilate M - dilate N = dilate (M-N) := by
  ext i j
  cases i <;> cases j <;> simp [dilate]

omit [DecidableEq A] [DecidableEq B] in
theorem dilate_square (M : Matrix A B ℂ) :
    dilate M * dilate M = fromBlocks (M*Mᴴ) 0 0 (Mᴴ*M) := by
  rw [dilate,fromBlocks_multiply]
  simp

omit [DecidableEq A] [DecidableEq B] in
theorem dilate_mass (M : Matrix A B ℂ) : HS (dilate M)^2 = 2 * HS M ^2 := by
  rw [HS_sq,hsSq,(dilate_herm M).eq,dilate_square,HS_sq,hsSq]
  simp only [Matrix.trace, Fintype.sum_sum_type,Matrix.diag_apply,fromBlocks_apply₁₁,
    fromBlocks_apply₂₂]
  change ((M*Mᴴ).trace+(Mᴴ*M).trace).re = 2 * (M*Mᴴ).trace.re
  rw [Matrix.trace_mul_comm Mᴴ M,Complex.add_re,two_mul]

omit [DecidableEq A] [DecidableEq B] in
theorem corner_norm (M : CMatrix (A ⊕ B)) :
    HS (M.submatrix Sum.inl Sum.inr) ≤ HS M := by
  apply le_of_sq_le_sq _ (HS_nonneg _)
  rw [HS_sq,HS_sq,hsSq_sum,hsSq_sum,Fintype.sum_sum_type]
  apply le_trans _ (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _))
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Fintype.sum_sum_type]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

def inclusion (A B : Type) [DecidableEq A] [DecidableEq B] : Matrix (A ⊕ B) B ℂ :=
  of fun a b => if a = Sum.inr b then 1 else 0

omit [Fintype C] [DecidableEq C] in
theorem column_inclusion (M : Matrix C (A ⊕ B) ℂ) (i : C) (j : B) :
    (M * inclusion A B) i j = M i (Sum.inr j) := by
  simp [Matrix.mul_apply,inclusion]

theorem dilate_inclusion (M : Matrix A B ℂ) :
    dilate M * dilate M * inclusion A B = inclusion A B * (Mᴴ*M) := by
  rw [dilate_square]
  ext i j
  rw [column_inclusion]
  cases i <;> simp [inclusion,Matrix.mul_apply]

end StrongAdditivity.Imaginary
