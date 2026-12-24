import StrongAdditivity.AlternatingRanges
import StrongAdditivity.EmbeddedClasses
import StrongAdditivity.MainResults
import StrongAdditivity.UniformFrame

/-! # Strict extension of both earlier sufficient conditions by Theorem 1B -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Qutrit

variable {d : Tri → ℝ}

/-- The normalized projector realizes every one of these spaces as a state support. -/
theorem scaledSpace_state (hd : ∀ i, 0 < d i) :
    ∃ ρ : State (Tri × Tri), supp ρ = scaledSpace d := by
  have : NeZero (Module.finrank ℂ (scaledSpace d)) := ⟨by rw [scaledSpace_dim hd]; decide⟩
  obtain ⟨V,hV⟩ := subspace_frame (scaledSpace d)
  refine ⟨frameState V,?_⟩
  rw [frame_support,imageSpace,Submodule.map_top,hV]

/-- Every nonzero element has rank two. The state has rank three and full local
supports, and no local bases confine the space to a row and a column. -/
theorem strict_extension (hd : ∀ i, 0 < d i)
    (ρ : State (Tri × Tri)) (h : supp ρ = scaledSpace d) :
    ρ.matrix.rank = 3 ∧ upperRank (supp ρ) = 2 ∧
    (∀ v ∈ supp ρ, v ≠ 0 → schmidtRank v = 2) ∧
    supp ρ.marginalA = ⊤ ∧ supp ρ.marginalB = ⊤ ∧
    ¬ UnitaryCross (supp ρ) ∧ StrongAt ρ := by
  have hf := full_of_reduced ρ (h.symm ▸ scaledSpace_reduced hd)
  have hr : Module.finrank ℂ (supp ρ) = 3 := h.symm ▸ scaledSpace_dim hd
  have hu : upperRank (supp ρ) = 2 := h.symm ▸ scaledSpace_upper hd
  have hc : ∀ v ∈ supp ρ, v ≠ 0 → schmidtRank v = 2 := h.symm ▸ scaledSpace_constant hd
  exact ⟨(rank_eq_dim ρ).trans hr,hu,hc,hf.1,hf.2,
    fun u => excludes_cross _ hr hc u.cross,
    strong_at ρ (Or.inr ((upperRank_le _ _).mp hu.le))⟩

end Qutrit

end StrongAdditivity
