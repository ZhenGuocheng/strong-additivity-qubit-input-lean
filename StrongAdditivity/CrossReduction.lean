import StrongAdditivity.CornerCriterion

/-! # One-row and one-column supports via a three-entry restriction -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix RankSpace

variable {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem corner_pure (h₆ : SixBlockEstimate)
    (z : PureVector ((Tri × (B × E)) × (D × F)))
    (hs : ∀ x ∈ supp z.state.marginalA, CornerProduct x) :
    PureBound ((register corner.frame B E).applyPureVector z) :=
  corner_of_inequality (fun y => corner_bound h₆ y) z hs

theorem pure_of_corner_image (h₆ : SixBlockEstimate)
    (z : PureVector (((Tri × B) × (Tri × E)) × (D × F)))
    (h : ∀ x ∈ supp z.state.marginalA, ∃ y, CornerProduct y ∧
      (register corner.frame B E).matrix *ᵥ y = x) : PureBound z :=
  corner_image_of_inequality (fun y => corner_bound h₆ y) z h

theorem cross_of_six (h₆ : SixBlockEstimate) : CrossPure :=
  cross_of_corner (fun y => corner_bound h₆ y)

theorem upper_two_reduction (h₂ : OneSmallPure) (h₆ : SixBlockEstimate) :
    UpperTwoPure := upper_two_of_cases h₂ (cross_of_six h₆) h₆

end StrongAdditivity
