import StrongAdditivity.ReducedRanks
import StrongAdditivity.ReducedKernel
import StrongAdditivity.ProperAlternating

/-! # The rank-two classification before the final singular value decomposition -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open RankSpace

variable {B E : Type} [Fintype B] [Fintype E]

/-- Equality with the image of all alternating matrices under two full-rank maps. -/
def EquivalentAlternating (K : Submodule ℂ (B × E → ℂ)) : Prop :=
  Fintype.card B = 3 ∧ Fintype.card E = 3 ∧
    ∃ (P : Matrix B Tri ℂ) (Q : Matrix E Tri ℂ),
      P.rank = Fintype.card Tri ∧ Q.rank = Fintype.card Tri ∧
      ∀ M : Matrix B E ℂ, M ∈ (supportMatrix K).range ↔
        ∃ H : CMatrix Tri, Hᵀ = -H ∧ M = P * H * Qᵀ

theorem FullRange.three {T : Type} {M : T → Matrix B E ℂ} (h : FullRange M)
    (hb : 3 ≤ Fintype.card B) (P : Matrix B Tri ℂ)
    (hf : ∀ x, ∃ N, M x = P * N) :
    Fintype.card B = 3 ∧ P.rank = Fintype.card Tri := by
  have ht : P.mulVecLin.range = ⊤ := by
    apply h
    intro x
    obtain ⟨N,he⟩ := hf x
    rw [he,Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have he : P.rank = Fintype.card B := by
    change Module.finrank ℂ P.mulVecLin.range = _
    rw [ht,finrank_top,Module.finrank_pi]
  have hp := P.rank_le_card_width
  rw [Fintype.card_fin] at hp ⊢
  omega

theorem equivalent_alternating (K : Submodule ℂ (B × E → ℂ))
    (hb : 3 ≤ Fintype.card B) (he : 3 ≤ Fintype.card E)
    (hr : Reduced K) (ha : Alternating (supportMatrix K))
    (hn : ¬ Cross (supportMatrix K)) : EquivalentAlternating K := by
  obtain ⟨P,Q,h⟩ := ha
  obtain ⟨hB,hP⟩ := hr.1.three hb P (by
    intro z
    obtain ⟨H,_,hh⟩ := h z
    exact ⟨_,hh.trans (Matrix.mul_assoc ..)⟩)
  obtain ⟨hE,hQ⟩ := hr.2.three he Q (by
    intro z
    obtain ⟨H,_,hh⟩ := h z
    rw [hh,Matrix.transpose_mul,Matrix.transpose_transpose]
    exact ⟨_,rfl⟩)
  have hin (x : K) : ∃ z, supportMatrix K x = alternatingImage P Q z := by
    obtain ⟨H,hh,hx⟩ := h x
    obtain ⟨z,rfl⟩ := alternating_onto H hh
    exact ⟨z,hx⟩
  refine ⟨hB,hE,P,Q,hP,hQ,fun M => ?_⟩
  constructor
  · rintro ⟨x,rfl⟩
    exact h x
  · rintro ⟨H,hh,rfl⟩
    obtain ⟨z,rfl⟩ := alternating_onto H hh
    by_contra hv
    exact hn (proper_image_cross K P Q hin (v := z) hv)

/-- Reducedness excludes a common line on either side, and hence upper rank one.
The remaining alternatives are a row and a column, or the entire alternating space. -/
theorem reduced_rank_cases (K : Submodule ℂ (B × E → ℂ))
    (hb : 3 ≤ Fintype.card B) (he : 3 ≤ Fintype.card E)
    (hl : FullRange (supportMatrix K))
    (hk : ∀ v : E → ℂ, (∀ z, supportMatrix K z *ᵥ v = 0) → v = 0)
    (hu : UpperRankLE K 2) : Cross (supportMatrix K) ∨ EquivalentAlternating K := by
  have hr := (reduced_iff_kernel K).mpr ⟨hl,hk⟩
  have hm := hr.upper_two (by omega) (by omega) hu
  rcases classify_support K hu with h₁|h₂|h₃|h₄|ha
  · have := (upperRank_le _ _).mpr h₁
    omega
  · exact (hr.1.not_small hb h₂.small).elim
  · exact (hr.2.not_small he h₃.small).elim
  · exact Or.inl h₄
  · by_cases hc : Cross (supportMatrix K)
    · exact Or.inl hc
    exact Or.inr (equivalent_alternating K hb he hr ha hc)

end StrongAdditivity
