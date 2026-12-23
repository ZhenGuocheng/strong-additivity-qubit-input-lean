import StrongAdditivity.AllColumns
import StrongAdditivity.VectorTable
import StrongAdditivity.RankConsequences

/-! # Unconditional two-row entropy compression and the upper-rank branch -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Columns

/-- The two-row compression bound, with arbitrary finite column index
and arbitrary rectangular blocks, including cells of mass zero. -/
theorem two_row_compression : TwoRowCompression := by
  intro E D F _ _ _ _ _ _ y
  have h := all_columns (table y)
  rw [table_entropy,table_offset,table_vector] at h
  linarith

theorem cross_pure : CrossPure := cross_of_rows two_row_compression

theorem small_pure : OneSmallPure :=
  small_of_compression two_row_compression

theorem upper_two_pure : UpperTwoPure :=
  upper_of_two_rows two_row_compression

variable {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

/-- Theorem 1 under (1B), without a bound on the dimension of the support. -/
theorem strong_upper_two (ω : State ((B × E) × (D × F)))
    (hu : UpperRankLE (supp ω.marginalA) 2) :
    EF ω.marginalA + EF ω.marginalB ≤ EF (groupPairs ω) :=
  strongAt_upper_two upper_two_pure ω.marginalA hu ω rfl

/-- The correlated row-and-column bound with arbitrary finite ancillary registers. -/
theorem strong_star (ω : State ((B × E) × (D × F)))
    (h : UnitaryCross (supp ω.marginalA)) : StrongBound ω :=
  mixed_star two_row_compression ω h

/-- Both alternatives of Theorem 1. -/
theorem strong_eligible (ω : State ((B × E) × (D × F))) (h : Eligible ω.marginalA) :
    EF ω.marginalA + EF ω.marginalB ≤ EF (groupPairs ω) :=
  strongAt_of_eligible two_block upper_two_pure ω.marginalA h ω rfl

end StrongAdditivity
