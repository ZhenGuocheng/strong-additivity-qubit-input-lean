import StrongAdditivity.EmbeddedClasses
import StrongAdditivity.MainResults

/-! # Consequences of the numerical rank tests in Sections 2–4 -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

omit [DecidableEq B] [DecidableEq E] in
theorem upperRank_le_min (K : Submodule ℂ (B × E → ℂ)) :
    upperRank K ≤ min (Fintype.card B) (Fintype.card E) :=
  (upperRank_le _ _).mpr fun v _ =>
    le_min (coeff v).rank_le_card_height (coeff v).rank_le_card_width

/-- A qubit output, a qubit environment, or a row and a column in local bases. -/
theorem previous_output_bound (V : ReferenceIsometry A (B × E))
    (h : Fintype.card B ≤ 2 ∨ Fintype.card E ≤ 2 ∨ UnitaryCross (imageSpace V ⊤)) :
    maxOutputRank V.outputChannel ≤ 2 := by
  rw [maxOutputRank_image]
  rcases or_assoc.mpr h with h | h
  · exact upperRank_of_local_dimension _ h
  · exact h.upperRank_le_two

theorem previous_strong (ρ : State (B × E))
    (h : Fintype.card B ≤ 2 ∨ Fintype.card E ≤ 2 ∨ UnitaryCross (supp ρ)) :
    StrongAt ρ := by
  apply strong_at
  apply (eligible_iff_ranks _).mpr
  right
  rcases or_assoc.mpr h with h | h
  · exact upperRank_of_local_dimension _ h
  · exact h.upperRank_le_two

theorem previous_communication [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (V : ReferenceIsometry A (B × E)) (Ψ : Channel C D)
    (h : Fintype.card B ≤ 2 ∨ Fintype.card E ≤ 2 ∨ UnitaryCross (imageSpace V ⊤)) :
    chi (V.outputChannel.prod Ψ) = chi V.outputChannel + chi Ψ ∧
    capacity V.outputChannel = chi V.outputChannel ∧
    capacity (V.outputChannel.prod Ψ) = chi V.outputChannel + capacity Ψ :=
  corollary_five V.outputChannel Ψ
    (Or.inr ((maxOutputRank_le _ _).mp (previous_output_bound V h)))

/-- The product-of-marginals comparison in the range covered by Theorem 1. -/
theorem cost_product_of_eligible (ω : State ((B × E) × (D × F))) (h : Eligible ω.marginalA) :
    EC (pairProd ω.marginalA ω.marginalB) ≤ EC (groupPairs ω) := by
  rw [(corollary_four _ h ω.marginalB).2]
  exact corollary_four_correlated ω h

end StrongAdditivity
