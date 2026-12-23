import StrongAdditivity.CornerRows
import StrongAdditivity.CornerCriterion
import StrongAdditivity.SupportForms

/-! # The row-and-column result for correlated extensions -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open RankSpace
variable {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem cross_of_rows (hc : TwoRowCompression) : CrossPure :=
  cross_of_corner (fun y => corner_two_rows hc y)

/-- The one-row-and-one-column support theorem for correlated mixed extensions. -/
theorem mixed_cross (hc : CrossPure) (ω : State ((B × E) × (D × F)))
    (h : Cross (supportMatrix (supp ω.marginalA))) : StrongBound ω := by
  obtain ⟨l,r,he⟩ := h
  apply strong_of_pure_on_support
  intro z hz
  exact hc z ⟨l,r,fun x => he ⟨x.val,hz x.property⟩⟩

theorem mixed_star (hc : TwoRowCompression) (ω : State ((B × E) × (D × F)))
    (h : UnitaryCross (supp ω.marginalA)) : StrongBound ω :=
  mixed_cross (cross_of_rows hc) ω h.cross

end StrongAdditivity
