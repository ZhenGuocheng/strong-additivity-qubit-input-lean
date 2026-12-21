import StrongAdditivity.ThinFactor

/-! # An exact isometric frame for a coordinate subspace -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem iso_injective (U : ReferenceIsometry A B) : Function.Injective U.matrix.mulVecLin := by
  intro x y he
  have hn := congrArg (fun v => U.matrixᴴ *ᵥ v) he
  simpa only [mulVecLin_apply, Matrix.mulVec_mulVec, U.isometry, Matrix.one_mulVec] using hn

theorem iso_range_dim (U : ReferenceIsometry A B) :
    Module.finrank ℂ U.matrix.mulVecLin.range = Fintype.card A := by
  rw [LinearMap.finrank_range_of_inj (iso_injective U), Module.finrank_pi]

theorem subspace_frame (S : Submodule ℂ (A → ℂ)) :
    ∃ V : ReferenceIsometry (Fin (Module.finrank ℂ S)) A, V.matrix.mulVecLin.range = S := by
  let J := Fin (Module.finrank ℂ S)
  let e : S ≃ₗ[ℂ] (J → ℂ) := (Module.finBasis ℂ S).equivFun
  let f : (J → ℂ) →ₗ[ℂ] A → ℂ := S.subtype.comp e.symm.toLinearMap
  let M : Matrix A J ℂ := LinearMap.toMatrix' f
  have hm : M.mulVecLin = f := by
    apply LinearMap.ext
    intro x
    exact LinearMap.toMatrix'_mulVec f x
  have hs : M.mulVecLin.range = S := by
    rw [hm]
    exact (LinearMap.range_comp_of_range_eq_top S.subtype e.symm.range).trans S.range_subtype
  have hr : M.rank = Fintype.card J := by
    change Module.finrank ℂ M.mulVecLin.range = _
    rw [hs, show Fintype.card J = _ from Fintype.card_fin _]
  obtain ⟨V,W,d,_,he⟩ := thin_factor M hr
  refine ⟨V, (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm⟩
  · apply hs.ge.trans
    rw [he, Matrix.mul_assoc, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [iso_range_dim, Fintype.card_fin]

end StrongAdditivity
