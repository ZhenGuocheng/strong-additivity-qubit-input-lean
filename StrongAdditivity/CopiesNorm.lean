import StrongAdditivity.BlockCopies

/-! # Uniform Hilbert–Schmidt control of the direct sum -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  {K : I → Matrix B E ℂ} {q : I → ℝ} {t : ℝ}

variable (B)

omit [DecidableEq D] [DecidableEq F] in
theorem copies_norm (Y : I → Matrix D F ℂ) :
    HS (copies B Y) = √(Fintype.card B:ℝ) * √(tupleMass Y) := by
  rw [← Real.sqrt_mul (by positivity),← copies_sq, Real.sqrt_sq (HS_nonneg _)]

omit [DecidableEq D] [DecidableEq F] in
theorem copies_close (Y Z : I → Matrix D F ℂ) (ht : 0 < t) (ht' : t ≤ 1) :
    let r := √(Fintype.card B:ℝ) * √(tupleMass Y + tupleMass Z + 1)
    HS (copies B Y) ≤ r ∧ HS (copies B (stepBlocks Y Z t)) ≤ 2*r ∧
    HS (copies B Y - copies B (stepBlocks Y Z t)) ≤ t*r := by
  have hy : 0 ≤ tupleMass Y := by
    rw [tupleMass_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hz : 0 ≤ tupleMass Z := by
    rw [tupleMass_eq]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  let r := √(Fintype.card B:ℝ) * √(tupleMass Y + tupleMass Z + 1)
  have hu : HS (copies B Y) ≤ r := by
    rw [copies_norm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
  have hv : HS (copies B Z) ≤ r := by
    rw [copies_norm]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_nonneg _)
  have hr := (HS_nonneg _).trans hu
  have hs : HS (t • copies B Z) ≤ t*r := by
    rw [HS_smul,abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hv ht.le
  refine ⟨hu,?_,?_⟩
  · rw [copies_step,two_mul]
    exact (HS_add _ _).trans (add_le_add hu (hs.trans (mul_le_of_le_one_left hr ht')))
  · rw [copies_step,sub_add_eq_sub_sub,sub_self,zero_sub,← neg_one_smul ℝ,HS_smul]
    simpa using hs

end StrongAdditivity.Imaginary
