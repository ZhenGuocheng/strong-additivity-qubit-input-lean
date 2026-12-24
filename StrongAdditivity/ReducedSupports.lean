import StrongAdditivity.ReducedSpace
import StrongAdditivity.LocalSupports

/-! # Reduced matrix spaces have full marginal supports -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

theorem exact_support_frame (ρ : State B) :
    ∃ U : ReferenceIsometry (Fin ρ.matrix.rank) B, supp ρ = U.matrix.mulVecLin.range := by
  obtain ⟨U,hu⟩ := support_frame ρ (Fintype.card_fin _)
  refine ⟨U,Submodule.eq_of_le_of_finrank_le hu ?_⟩
  rw [iso_range_dim,Fintype.card_fin,rank_eq_dim ρ]

theorem full_of_reduced (ρ : State (B × E)) (h : Reduced (supp ρ)) :
    supp ρ.marginalA = ⊤ ∧ supp ρ.marginalB = ⊤ := by
  obtain ⟨U,hu⟩ := exact_support_frame ρ.marginalA
  obtain ⟨V,hv⟩ := exact_support_frame ρ.marginalB
  have hs := local_support U V ρ hu.le hv.le
  constructor
  · apply h.1
    intro z
    change (coeff z.val).mulVecLin.range ≤ _
    obtain ⟨w,_,he⟩ := (mem_imageSpace ..).mp (hs z.property)
    rw [← he,coeff_local,Matrix.mul_assoc,Matrix.mulVecLin_mul,hu]
    exact LinearMap.range_comp_le_range _ _
  · apply h.2
    intro z
    change (coeff z.val)ᵀ.mulVecLin.range ≤ _
    obtain ⟨w,_,he⟩ := (mem_imageSpace ..).mp (hs z.property)
    rw [← he,coeff_local,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mulVecLin_mul,hv]
    exact LinearMap.range_comp_le_range _ _

theorem reduced_iff_full (ρ : State (B × E)) :
    Reduced (supp ρ) ↔ supp ρ.marginalA = ⊤ ∧ supp ρ.marginalB = ⊤ :=
  ⟨full_of_reduced ρ,fun h => reduced_of_full ρ h.1 h.2⟩

end StrongAdditivity
