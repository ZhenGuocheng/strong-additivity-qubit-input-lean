import StrongAdditivity.LocalLift
import StrongAdditivity.SubspaceFrame
import StrongAdditivity.SkewFrame
import StrongAdditivity.SixJensen

/-! # Transfer of the skew-symmetric result to the original registers -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A B C E D F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem restrict_left (V : ReferenceIsometry A B) (S : Submodule ℂ (A → ℂ))
    (z : PureVector (B × C)) (h : supp z.state.marginalA ≤ imageSpace V S) :
    ∃ y : PureVector (A × C), V.applyPureVector y = z ∧ supp y.state.marginalA ≤ S := by
  have hr : supp z.state.marginalA ≤ V.matrix.mulVecLin.range := by
    intro w hw
    obtain ⟨v,_,he⟩ := h hw
    exact ⟨v,he⟩
  obtain ⟨y,rfl⟩ := expand_in V z hr
  refine ⟨y, rfl, ?_⟩
  rw [apply_left, supp_lift] at h
  intro v hv
  obtain ⟨w,hw,he⟩ := h (show V.matrix.mulVecLin v ∈ imageSpace V (supp y.state.marginalA)
    from ⟨v,hv,rfl⟩)
  rwa [← iso_injective V he]

theorem pure_of_local (L : ReferenceIsometry A B) (R : ReferenceIsometry C E)
    (S : Submodule ℂ (A × C → ℂ)) (z : PureVector ((B × E) × (D × F)))
    (hz : supp z.state.marginalA ≤ imageSpace (L.prod R) S)
    (hb : ∀ y : PureVector ((A × C) × (D × F)), supp y.state.marginalA ≤ S → PureBound y) :
    PureBound z := by
  obtain ⟨y,rfl,hy⟩ := restrict_left (L.prod R) S z hz
  exact (pureBound_local L R y).mpr (hb y hy)

theorem scaled_support (K : Submodule ℂ (B × E → ℂ)) (hs : ScaledSkew (supportMatrix K)) :
    ∃ (L : ReferenceIsometry Tri B) (R : ReferenceIsometry Tri E)
      (d : Tri → ℝ) (hd : ∀ i, 0 < d i), K ≤ imageSpace (L.prod R)
        (EdgeWeights.scaled d hd).frame.matrix.mulVecLin.range := by
  obtain ⟨L,R,d,hd,hh⟩ := hs
  refine ⟨L,R,d,hd,fun z hz => ?_⟩
  obtain ⟨H,hH,he⟩ := hh ⟨z,hz⟩
  obtain ⟨v,hv⟩ := skew_coordinates d hd H hH
  refine ⟨(EdgeWeights.scaled d hd).frame.matrix *ᵥ v, ⟨v,rfl⟩, ?_⟩
  apply coeff_injective
  rw [Matrix.mulVecLin_apply, coeff_local, hv]
  exact he.symm

theorem pure_scaled (h6 : SixBlockEstimate) (z : PureVector ((B × E) × (D × F)))
    (hs : ScaledSkew (supportMatrix (supp z.state.marginalA))) : PureBound z := by
  obtain ⟨L,R,d,hd,hh⟩ := scaled_support _ hs
  apply pure_of_local L R _ z hh
  intro y hy
  exact (strong_pure_iff y).mp (scaled_of_blocks h6 d hd _ hy)

end StrongAdditivity
