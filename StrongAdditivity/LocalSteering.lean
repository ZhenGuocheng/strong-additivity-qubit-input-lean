import StrongAdditivity.EnsembleTag
import StrongAdditivity.Wires

/-! # Local instruments and their untouched marginal -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def swapKet (x : PureVector (A × B)) := x.reindex (Equiv.prodComm A B)

@[simp] theorem swapKet_right (x : PureVector (A × B)) :
    (swapKet x).state.marginalB = x.state.marginalA := by
  rw [swapKet,PureVector.reindex_state]
  exact flip_right x.state

/-- The label belongs to the measuring party until it is read. -/
def post (X : Type) [Fintype X] [DecidableEq X] (w : Law I)
    (y : I → PureVector (A × B)) :=
  (tagged X w y).reindex (Equiv.prodAssoc (I ⊕ X) A B).symm

theorem post_remote (X : Type) [Fintype X] [DecidableEq X] (w : Law I)
    (y : I → PureVector (A × B)) :
    (post X w y).state.marginalB = w.mix fun i => (y i).state.marginalB := by
  have he := Law.mix_marginalB w (fun i => (y i).state)
  rw [← he,← tagged_marginal X w y,post,PureVector.reindex_state]
  apply State.ext
  ext a b
  simp only [State.marginalB_matrix,partialTraceA,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

/-- An instrument realized by a local isometry followed by reading its outcome. -/
def Steers (x : PureVector (C × B)) (w : Law I) (y : I → PureVector (A × B)) : Prop :=
  ∃ V : ReferenceIsometry C ((I ⊕ C) × A), post C w y = V.applyPureVector x

theorem steers_iff (x : PureVector (C × B)) (w : Law I) (y : I → PureVector (A × B)) :
    Steers x w y ↔ (w.mix fun i => (y i).state.marginalB) = x.state.marginalB := by
  rw [← post_remote C w y]
  constructor
  · rintro ⟨V,h⟩
    rw [h]
    exact State.ext (V.applyPureVector_purifies (Ψ := x) (ρ := x.state.marginalB) rfl)
  intro h
  have hp : (post C w y).Purifies x.state.marginalB := congrArg State.matrix h
  apply PureVector.exists_referenceIsometry_applyPureVector_eq_of_purifies_same_state
    (Ψ := x) (ρ := x.state.marginalB) rfl hp
  let a := Classical.choice (w.mix fun i => (y i).state.marginalA).nonempty
  exact Fintype.card_le_of_injective (fun c : C => ((Sum.inr c : I ⊕ C),a))
    (by intro u v e; exact Sum.inr.inj (congrArg Prod.fst e))

end Preparation

end StrongAdditivity
