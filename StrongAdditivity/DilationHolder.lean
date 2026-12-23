import StrongAdditivity.CopiesNorm
import StrongAdditivity.CoefficientFactors
import StrongAdditivity.ScaledDefect

/-! # The dimension-independent Hölder bound from imaginary powers -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  {K : I → Matrix B E ℂ} {q : I → ℝ} {t : ℝ}

variable [Nonempty I]

omit [DecidableEq E] in
theorem defect_total (K : I → Matrix B E ℂ) (Y : I → Matrix D F ℂ) :
    defect K Y = total (leftFactor I B D) (rightFactor K F)
      (Fintype.card I:ℝ) (copies B Y) := by
  rw [defect,factorization,factorization,total,gamma_copies]

theorem dilation_holder (hk : OrthogonalMap K q) (hq : ∀ i, q i ≤ 1)
    (Y Z : I → Matrix D F ℂ) (ht : 0 < t) (ht' : t ≤ 1) :
    HS (defect K (stepBlocks Y Z t) - defect K Y) ≤
      405 * (Fintype.card I:ℝ)^3 * √(Fintype.card B:ℝ) *
        √(tupleMass Y + tupleMass Z + 1) * √t := by
  have hi : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  obtain ⟨h₁,h₂,h₃⟩ := copies_close B Y Z ht ht'
  have hh := scaled_bound (left_contraction I B D) (right_contraction F hk hq) hi ht ht'
    h₁ h₂ h₃
  rw [defect_total,defect_total K Y]
  have hrev (X Y : Matrix (B × D) (E × F) ℂ) : HS (X-Y) = HS (Y-X) := by
    rw [← neg_sub,← neg_one_smul ℝ,HS_smul]
    simp
  rw [hrev]
  exact hh.trans_eq (by ring)

end StrongAdditivity.Imaginary
