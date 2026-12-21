import StrongAdditivity.CrossLabel
import StrongAdditivity.CornerRoof
import StrongAdditivity.UpperReduction

/-! # One-row and one-column supports via a three-entry restriction -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix RankSpace

variable {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem normalize_cross [Nonempty B] [Nonempty E] (K : Submodule ℂ (B × E → ℂ))
    (h : Cross (supportMatrix K)) :
    ∃ (u : PureVector B) (v : PureVector E), ∀ x ∈ K,
      ∃ (m : B → ℂ) (s : E → ℂ), ∀ i j, x (i,j) = u.amp i * s j + m i * v.amp j := by
  obtain ⟨l,r,h⟩ := h
  refine ⟨normalized l, normalized r, fun x hx => ?_⟩
  obtain ⟨m,s,he⟩ := h ⟨x,hx⟩
  refine ⟨(√(mass r) : ℂ) • m, (√(mass l) : ℂ) • s, fun i j => ?_⟩
  have hl : (√(mass l) : ℂ) * (normalized l).amp i = l i := congrFun (sqrt_smul_normalized l) i
  have hr : (√(mass r) : ℂ) * (normalized r).amp j = r j := congrFun (sqrt_smul_normalized r) j
  have he' : x (i,j) = l i * s j + m i * r j := he i j
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination he' - s j * hl - m i * hr

theorem pure_of_corner_image (h₆ : SixBlockEstimate)
    (z : PureVector (((Tri × B) × (Tri × E)) × (D × F)))
    (h : ∀ x ∈ supp z.state.marginalA, ∃ y, CornerProduct y ∧
      (register corner.frame B E).matrix *ᵥ y = x) : PureBound z := by
  let W := register corner.frame B E
  have hh : supp z.state.marginalA ≤ W.matrix.mulVecLin.range := by
    intro x hx
    obtain ⟨y,_,hy⟩ := h x hx
    exact ⟨y,hy⟩
  obtain ⟨q,rfl⟩ := expand_in W z hh
  apply corner_pure h₆ q
  intro x hx
  rw [apply_left, supp_lift] at h
  obtain ⟨y,hy,he⟩ := h (W.matrix.mulVecLin x) ⟨x,hx,rfl⟩
  have hxy : y = x := iso_injective W he
  rwa [← hxy]

theorem cross_of_six (h₆ : SixBlockEstimate) : CrossPure := by
  intro B E D F _ _ _ _ _ _ _ _ z h
  let : Nonempty B := z.state.marginalA.marginalA.nonempty
  let : Nonempty E := z.state.marginalA.marginalB.nonempty
  obtain ⟨u,v,hc⟩ := normalize_cross _ h
  let L := tag u 0 (by decide)
  let R := tag v 2 (by decide)
  apply (pureBound_local L R z).mp
  apply pure_of_corner_image h₆
  rw [apply_left, supp_lift]
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨m,s,he⟩ := hc x hx
  exact encode_cross u v m s he

theorem upper_two_reduction (h₂ : OneSmallPure) (h₆ : SixBlockEstimate) :
    UpperTwoPure := upper_two_of_cases h₂ (cross_of_six h₆) h₆

end StrongAdditivity
