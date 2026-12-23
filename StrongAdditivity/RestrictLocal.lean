import StrongAdditivity.LocalSupports

/-! # Reduction to full local supports before applying Lemma S2 -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C E D F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem supp_top_of_rank (ρ : State A) (h : Fintype.card A = ρ.matrix.rank) :
    supp ρ = ⊤ := by
  apply Submodule.eq_of_le_of_finrank_le le_top
  rw [finrank_top,Module.finrank_pi,← rank_eq_dim]
  exact h.le

def FullLocalPure : Prop :=
  ∀ {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (z : PureVector ((B × E) × (D × F))),
    supp z.state.marginalA.marginalA = ⊤ → supp z.state.marginalA.marginalB = ⊤ →
      UpperRankLE (supp z.state.marginalA) 2 → PureBound z

theorem local_transfer (hf : FullLocalPure) (U : ReferenceIsometry A B)
    (V : ReferenceIsometry C E) (z : PureVector ((A × C) × (D × F)))
    (hl : Fintype.card A = ((U.prod V).applyPureVector z).state.marginalA.marginalA.matrix.rank)
    (hr : Fintype.card C = ((U.prod V).applyPureVector z).state.marginalA.marginalB.matrix.rank)
    (hu : UpperRankLE (supp ((U.prod V).applyPureVector z).state.marginalA) 2) :
    PureBound ((U.prod V).applyPureVector z) := by
  rw [apply_left, lift_left,rank_lift] at hl
  rw [apply_left, lift_right,rank_lift] at hr
  rw [apply_left] at hu
  exact (pureBound_local U V z).mpr
    (hf z (supp_top_of_rank _ hl) (supp_top_of_rank _ hr) (upper_local U V _ hu))

theorem restrict_local (hf : FullLocalPure) : UpperTwoPure := by
  intro B E D F _ _ _ _ _ _ _ _ z h
  let A := Fin z.state.marginalA.marginalA.matrix.rank
  let C := Fin z.state.marginalA.marginalB.matrix.rank
  have hl : Fintype.card A = z.state.marginalA.marginalA.matrix.rank := Fintype.card_fin _
  have hr : Fintype.card C = z.state.marginalA.marginalB.matrix.rank := Fintype.card_fin _
  obtain ⟨U,hU⟩ := support_frame _ hl
  obtain ⟨V,hV⟩ := support_frame _ hr
  obtain ⟨y,he,_⟩ := restrict_left (U.prod V) ⊤ z (local_support U V _ hU hV)
  refine (congrArg PureBound he).mp (local_transfer hf U V y ?_ ?_ ?_)
  · exact hl.trans (congrArg (fun w => w.state.marginalA.marginalA.matrix.rank) he.symm)
  · exact hr.trans (congrArg (fun w => w.state.marginalA.marginalB.matrix.rank) he.symm)
  · rw [he]
    exact h

end StrongAdditivity
