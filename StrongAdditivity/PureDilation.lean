import StrongAdditivity.Parallel
import StrongAdditivity.SchmidtImages

/-! # The two support images and output entropy of a pure joint input -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- Every pure component in the lifted support comes from a unit input. -/
theorem minimum_le_lift_formation (V : ReferenceIsometry A (B × E)) (ρ : State A) :
    Smin V.outputChannel ≤ EF (liftState V ρ) := by
  apply le_roof_of_support ent_continuous
  intro y hy
  rw [supp_lift] at hy
  obtain ⟨x,_,rfl⟩ := pullback_ket V _ y hy
  rw [ent,liftKet_state,← output_eq_left]
  exact Smin_le _ _

theorem lifted_joint_entropy (V : ReferenceIsometry A (B × E))
    (W : ReferenceIsometry C (D × F)) (z : PureVector (A × C)) :
    EF (groupPairs (liftState (V.prod W) z.state)) =
      entropy ((V.outputChannel.prod W.outputChannel).applyState z.state) := by
  rw [output_joint,← liftKet_state,EF_group_pure]

/-- Marginal supports and the rank of the joint marginal before regrouping. -/
theorem lifted_schmidt_supports (V : ReferenceIsometry A (B × E))
    (W : ReferenceIsometry C (D × F)) (z : PureVector (A × C)) :
    let ω := liftState (V.prod W) z.state
    supp ω.marginalA = imageSpace V (supp z.state.marginalA) ∧
    supp ω.marginalB = imageSpace W (supp z.state.marginalB) ∧
    ω.marginalA.matrix.rank = schmidtRank z.amp := by
  obtain ⟨s⟩ := schmidt_expansion z
  exact s.images V W

theorem pure_lift_lower (V : ReferenceIsometry A (B × E))
    (W : ReferenceIsometry C (D × F)) (z : PureVector (A × C))
    (h : StrongBound (liftState (V.prod W) z.state)) :
    Smin V.outputChannel + Smin W.outputChannel ≤
      entropy ((V.outputChannel.prod W.outputChannel).applyState z.state) := by
  rw [StrongBound,lift_left,lift_right,lifted_joint_entropy] at h
  exact (add_le_add (minimum_le_lift_formation V _) (minimum_le_lift_formation W _)).trans h

end StrongAdditivity
