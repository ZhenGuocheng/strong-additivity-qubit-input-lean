import StrongAdditivity.PureDilation
import StrongAdditivity.RankMaxima
import StrongAdditivity.TwoRow

/-! # Corollary 2 on the two Schmidt supports of a pure input -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- Either marginal of the dilated pure state can be used in Theorem 1. -/
theorem pure_support_criterion (V : ReferenceIsometry A (B × E))
    (W : ReferenceIsometry C (D × F)) (z : PureVector (A × C))
    (h : schmidtRank z.amp ≤ 2 ∨ upperRank (imageSpace V (supp z.state.marginalA)) ≤ 2 ∨
      upperRank (imageSpace W (supp z.state.marginalB)) ≤ 2) :
    Smin V.outputChannel + Smin W.outputChannel ≤
      entropy ((V.outputChannel.prod W.outputChannel).applyState z.state) := by
  apply pure_lift_lower V W z
  obtain ⟨hl,hr,hd⟩ := lifted_schmidt_supports V W z
  rcases h with h|h|h
  · exact strong_eligible _ (Or.inl (hd.trans_le h))
  · rw [← hl,upperRank_le] at h
    exact strong_eligible _ (Or.inr h)
  · rw [← hr,upperRank_le] at h
    rw [← strong_flip_iff]
    apply strong_eligible
    exact Or.inr (by rwa [flip_left])

/-- The numerical ranks of the two image spaces and the two Schmidt supports. -/
theorem necessary_ranks (V : ReferenceIsometry A (B × E)) (W : ReferenceIsometry C (D × F))
    (z : PureVector (A × C)) (h : Violation V.outputChannel W.outputChannel z.state) :
    Module.finrank ℂ (supp z.state.marginalA) = Module.finrank ℂ (supp z.state.marginalB) ∧
    3 ≤ Module.finrank ℂ (supp z.state.marginalA) ∧
    3 ≤ upperRank (imageSpace V (supp z.state.marginalA)) ∧
    3 ≤ upperRank (imageSpace W (supp z.state.marginalB)) := by
  have hn := mt (pure_support_criterion V W z) h.not_ge
  rw [not_or,not_or,not_le,not_le,not_le] at hn
  rw [← rank_eq_dim,← rank_eq_dim,rank_left,rank_right]
  exact ⟨rfl,hn⟩

/-- A partner-independent bound for every pure input under the global channel test. -/
theorem global_pure_minimum (V : ReferenceIsometry A (B × E))
    (W : ReferenceIsometry C (D × F))
    (h : Fintype.card A ≤ 2 ∨ maxOutputRank V.outputChannel ≤ 2)
    (z : PureVector (A × C)) :
    Smin V.outputChannel + Smin W.outputChannel ≤
      entropy ((V.outputChannel.prod W.outputChannel).applyState z.state) := by
  apply pure_support_criterion
  rcases h with h|h
  · rw [← rank_left z]
    exact Or.inl (z.state.marginalA.matrix.rank_le_card_width.trans h)
  · rw [maxOutputRank_image] at h
    exact Or.inr (Or.inl ((upperRank_mono (Submodule.map_mono le_top)).trans h))

theorem minimum_by_supports [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ maxOutputRank Φ ≤ 2) :
    Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ := by
  apply (Smin_product_le Φ Ψ).antisymm
  apply le_Smin_of_pure
  intro z
  have hh := global_pure_minimum Φ.krausStinespring Ψ.krausStinespring
    (by rwa [Channel.krausStinespring_outputChannel]) z
  rwa [Channel.krausStinespring_outputChannel,Channel.krausStinespring_outputChannel] at hh

end StrongAdditivity
