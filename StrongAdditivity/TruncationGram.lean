import StrongAdditivity.SpectrumTail
import StrongAdditivity.Diagonal

/-! # The norm, overlap and rank after cutting a Schmidt spectrum -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {z : PureVector (A × B)} (s : SVDBasis (coeff z.amp))

def cropped (T : ℝ) := s.L.matrix * realDiag (keep s T) * s.R.matrixᴴ

def unscaled (T : ℝ) : A × B → ℂ := fun p => cropped s T p.1 p.2

theorem cropped_rank (T : ℝ) (d : ℕ) (hd : Real.exp T ≤ d) :
    schmidtRank (unscaled s T) ≤ d := by
  change (cropped s T).rank ≤ d
  refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
  exact_mod_cast (keep_dimension s T).trans hd

theorem cropped_inner (T : ℝ) :
    star z.amp ⬝ᵥ unscaled s T = ((1 - discarded s T : ℝ) : ℂ) ∧
    star (unscaled s T) ⬝ᵥ unscaled s T = ((1 - discarded s T : ℝ) : ℂ) := by
  rw [← hsInner_coeff,← hsInner_coeff,← keep_sum,Complex.ofReal_sum]
  have he : coeff (unscaled s T) = cropped s T := rfl
  rw [he,cropped]
  constructor
  · conv_lhs => lhs; rw [s.eqn]
    rw [hsInner_isometries,realDiag,realDiag,hsInner_diagonal]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : T < surprisal s i <;> simp [keep,h,sq]
  rw [hsInner_isometries,realDiag,hsInner_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  simp [sq]

theorem cropped_mass (T : ℝ) : mass (unscaled s T) = 1 - discarded s T := by
  rw [mass,rankOneMatrix_trace,dotProduct_comm]
  exact congrArg Complex.re (cropped_inner s T).2

end Preparation

end StrongAdditivity
