import StrongAdditivity.LogCharge

/-! # Applying Lemma S1(i) with the supporting cost at the full-rank marginal -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped ComplexOrder MatrixOrder
variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

/-- Inequality (kl) via the affine support of the penalized roof. -/
theorem supported_kl (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F)))
    (hr : y.state.marginalA.matrix.rank = Fintype.card I) (hs : ScalarDominance V y) :
    klRoof V.outputChannel (outcome y) y.state.marginalA + retained y ≤ jointEnt V y := by
  have hp := positive_outcome_of_full_rank y hr
  obtain ⟨H,hH,he,_,hb⟩ := kl_support V.outputChannel hp _ hr
  obtain ⟨x,hx⟩ := hs (logCharge H (outcome y)) (logCharge_herm hH _)
  rw [logCharge_scalar V H hp,logCharge_blocks,he] at hx
  linarith only [hx,hb x]

theorem supported_retained (V : ReferenceIsometry I (B × E))
    (y : PureVector (I × (D × F))) (hr : y.state.marginalA.matrix.rank = Fintype.card I)
    (hs : ScalarDominance V y) :
    EF (V.applyPureVector y).state.marginalA + retained y ≤ jointEnt V y := by
  rw [apply_left,← msw_roof]
  have hp := positive_outcome_of_full_rank y hr
  exact (add_le_add (outputRoof_le_kl V.outputChannel hp _) le_rfl).trans
    (supported_kl V y hr hs)

end StrongAdditivity
