import StrongAdditivity.SmallRange
import StrongAdditivity.Phases
import StrongAdditivity.SubspaceFrame
import StrongAdditivity.Expansion

/-! # Full local supports and reduced matrix spaces -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT RankSpace

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

def FullRange {T I J : Type} [Fintype J] (M : T → Matrix I J ℂ) : Prop :=
  ∀ S : Submodule ℂ (I → ℂ), (∀ z, (M z).mulVecLin.range ≤ S) → S = ⊤

def Reduced (K : Submodule ℂ (B × E → ℂ)) : Prop :=
  FullRange (supportMatrix K) ∧ FullRange (fun z => (supportMatrix K z)ᵀ)

theorem reduced_of_full (ρ : State (B × E)) (hl : supp ρ.marginalA = ⊤)
    (hr : supp ρ.marginalB = ⊤) : Reduced (supp ρ) := by
  obtain ⟨I,inst,w,x,hp,he,_⟩ := EF_attained ρ
  have hmem (i : I) : (x i).amp ∈ supp ρ := by
    rw [← he]
    exact w.ket_mem_mix x (hp i)
  constructor
  · intro S hS
    apply top_unique
    rw [← hl,← he,Law.mix_marginalA]
    apply Law.supp_mix_le
    intro i _
    rw [coeff_range]
    exact hS ⟨_,hmem i⟩
  · intro S hS
    apply top_unique
    rw [← hr,← he,Law.mix_marginalB]
    apply Law.supp_mix_le
    intro i _
    rw [supp,pure_right,Matrix.mulVecLin_mul]
    exact (LinearMap.range_comp_le_range _ _).trans (hS ⟨_,hmem i⟩)

omit [DecidableEq B] [DecidableEq E] in
theorem FullRange.not_small {T : Type} {M : T → Matrix B E ℂ}
    (h : FullRange M) (hb : 3 ≤ Fintype.card B) : ¬ SmallRange M := by
  rintro ⟨S,hd,hs⟩
  rw [h S hs,finrank_top,Module.finrank_pi] at hd
  omega

omit [DecidableEq E] in
theorem FullRange.dimension {T : Type} {M : T → Matrix B E ℂ}
    (h : FullRange M) (U : ReferenceIsometry Tri B)
    (he : ∀ z, ∃ W, M z = U.matrix * W) :
    Fintype.card B = 3 ∧ U.matrix * U.matrixᴴ = 1 := by
  have ht : U.matrix.mulVecLin.range = ⊤ := by
    apply h
    intro z
    obtain ⟨W,hw⟩ := he z
    rw [hw,Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hd := iso_range_dim U
  rw [ht,finrank_top,Module.finrank_pi,Fintype.card_fin] at hd
  refine ⟨hd,?_⟩
  apply Matrix.mulVec_injective
  funext y
  obtain ⟨v,rfl⟩ := LinearMap.range_eq_top.mp ht y
  rw [Matrix.one_mulVec,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mul_assoc,
    U.isometry,Matrix.mul_one]

end StrongAdditivity
