import StrongAdditivity.QutritExamples
import StrongAdditivity.RankMaxima
import StrongAdditivity.AlternatingSupports

/-! # Numerical joint and upper ranks in the two qutrit examples -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Qutrit

theorem rankPair.numeric {ρ : State (Tri × Tri)} {r u : ℕ} (h : rankPair ρ r u) :
    Module.finrank ℂ (supp ρ) = r ∧ upperRank (supp ρ) = u := by
  obtain ⟨hr,hu,v,hv,he⟩ := h
  refine ⟨(rank_eq_dim ρ).symm.trans hr,((upperRank_le _ _).mpr hu).antisymm ?_⟩
  exact he.symm.trans_le ((upperRank_le _ _).mp le_rfl v hv)

theorem second_scaledSpace : supp (frameState second) = scaledSpace scales := by
  rw [frame_support]
  ext v
  exact (second_space v).trans (mem_scaledSpace _ _).symm

theorem example_ranks :
    (Module.finrank ℂ (supp (frameState first)) = 2 ∧ upperRank (supp (frameState first)) = 3) ∧
    (Module.finrank ℂ (supp (frameState second)) = 3 ∧ upperRank (supp (frameState second)) = 2) :=
  ⟨first_pair.numeric,second_pair.numeric⟩

theorem channel_maxima :
    maxOutputRank first.outputChannel = 3 ∧ maxOutputRank second.outputChannel = 2 := by
  rw [maxOutputRank_image,maxOutputRank_image,← frame_support,← frame_support]
  exact ⟨example_ranks.1.2,example_ranks.2.2⟩

end Qutrit

end StrongAdditivity
