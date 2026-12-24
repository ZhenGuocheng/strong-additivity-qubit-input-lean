import StrongAdditivity.RankThreeExample
import StrongAdditivity.ConsequencesOfRanks

/-! # Minimum output entropy for the channels from the rank-three example -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace RankThree

theorem first_minimum : Smin V.outputChannel = Real.binEntropy (1/4) := by
  apply le_antisymm
  · obtain ⟨x,hx,he⟩ := minimum_BE.1
    rw [marginal_BE,frame_support] at hx
    obtain ⟨v,_,rfl⟩ := pullback_ket V ⊤ x hx
    rw [← he,← signal_eq_ent]
    exact Smin_le V.outputChannel v.state
  · apply le_Smin_of_pure
    intro x
    change _ ≤ signal V.outputChannel x
    rw [signal_eq_ent]
    apply minimum_BE.2
    refine ⟨liftKet V x,?_,rfl⟩
    rw [marginal_BE,frame_support,mem_imageSpace]
    exact ⟨x.amp,Submodule.mem_top,rfl⟩

theorem second_minimum : Smin W.outputChannel = 0 := by
  have hu : Smin W.outputChannel ≤ EF (frameState W) := minimum_le_lift_formation W _
  rw [← marginal_DF,formation_DF] at hu
  exact hu.antisymm (le_Smin_of_pure _ (fun x => entropy_nonneg _))

/-- The retained Bell average fails, while these two channels attain the product minimum. -/
theorem product_minimum :
    Smin (V.outputChannel.prod W.outputChannel) =
      Smin V.outputChannel + Smin W.outputChannel ∧
    Smin (V.outputChannel.prod W.outputChannel) = Real.binEntropy (1/4) := by
  have hr := previous_output_bound V (Or.inl (Fintype.card_fin 2).le)
  have he := corollary_two V.outputChannel W.outputChannel
    (Or.inr ((maxOutputRank_le _ _).mp hr))
  refine ⟨he,?_⟩
  rw [he,first_minimum,second_minimum,add_zero]

end RankThree

end StrongAdditivity
