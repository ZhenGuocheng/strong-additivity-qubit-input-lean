import StrongAdditivity.CornerEmbedding
import StrongAdditivity.SmallReduction

/-! # The three-entry bound as a two-row compression -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C E D F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem entropy_local (L : ReferenceIsometry A B) (R : ReferenceIsometry C E)
    (z : PureVector ((A × C) × (D × F))) :
    entropy (groupPairs ((L.prod R).applyPureVector z).state).marginalA =
      entropy (groupPairs z.state).marginalA := by
  rw [groupPairs,groupPairs,← PureVector.reindex_state,← PureVector.reindex_state,group_local]
  exact ent_local _ _ _

theorem corner_two_rows (hc : TwoRowCompression) (y : PureVector (Tri × (D × F))) :
    FilteredBound corner.frame y := by
  have h := hc (Corner.sparse.applyPureVector y)
  have hv : retained (Corner.sparse.applyPureVector y) = retained y :=
    Injection.entropy_sum Corner.cell Corner.injective y
  have hr : rootKet (outcome (Corner.sparse.applyPureVector y)) =
      liftKet Corner.sparse (rootKet (outcome y)) :=
    Injection.root Corner.cell Corner.injective y
  rw [hr,hv] at h
  rw [FilteredBound,signal_eq_ent,jointEnt,Corner.decompose,liftKet_comp,ent_local,
    apply_comp,entropy_local]
  exact h

end StrongAdditivity
