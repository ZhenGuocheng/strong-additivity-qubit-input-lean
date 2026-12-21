import StrongAdditivity.CommonFactor
import StrongAdditivity.SmallRange
import StrongAdditivity.Cycle

/-! # Classification by local isometries and a positive diagonal scaling -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT RankSpace

variable {T B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

def ScaledSkew (M : T → Matrix B E ℂ) :=
  ∃ (L : ReferenceIsometry Tri B) (R : ReferenceIsometry Tri E) (d : Tri → ℝ),
    (∀ i, 0 < d i) ∧ ∀ z, ∃ H : CMatrix Tri,
      Hᵀ = -H ∧ M z = L.matrix * (realDiag d * H) * R.matrixᵀ

theorem alternating_reduction (M : T → Matrix B E ℂ) (h : Alternating M) :
    SmallRange M ∨ SmallRange (fun z => (M z)ᵀ) ∨ ScaledSkew M := by
  obtain ⟨P,Q,hM⟩ := h
  by_cases hP : P.rank ≤ 2
  · left
    apply small_of_factor P hP
    intro z
    obtain ⟨H,_,he⟩ := hM z
    exact ⟨H * Qᵀ, he.trans (Matrix.mul_assoc ..)⟩
  by_cases hQ : Q.rank ≤ 2
  · right; left
    apply small_of_factor Q hQ
    intro z
    obtain ⟨H,_,he⟩ := hM z
    exact ⟨(P * H)ᵀ, by rw [he, Matrix.transpose_mul, Matrix.transpose_transpose]⟩
  have full {I : Type} (A : Matrix I Tri ℂ) (hr : ¬ A.rank ≤ 2) :
      A.rank = Fintype.card Tri := by
    have hb := Matrix.rank_le_card_width A
    simp only [Tri, Fintype.card_fin] at hb ⊢
    omega
  obtain ⟨L,R,d,S,hd,hL,hR⟩ := common_factor P Q (full P hP) (full Q hQ)
  refine Or.inr (Or.inr ⟨L,R,d,hd,fun z => ?_⟩)
  obtain ⟨H,hH,he⟩ := hM z
  refine ⟨S * H * Sᵀ, ?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hH, Matrix.neg_mul,
      Matrix.mul_neg, Matrix.mul_assoc]
  · rw [he, hL, hR, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

theorem local_classification (K : Submodule ℂ (B × E → ℂ)) (hK : UpperRankLE K 2) :
    UpperRankLE K 1 ∨ SmallRange (supportMatrix K) ∨
      SmallRange (fun z => (supportMatrix K z)ᵀ) ∨ Cross (supportMatrix K) ∨
      ScaledSkew (supportMatrix K) := by
  rcases classify_support K hK with h | hl | hr | hc | ha
  · exact Or.inl h
  · exact Or.inr (Or.inl hl.small)
  · exact Or.inr (Or.inr (Or.inl hr.small))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
  · rcases alternating_reduction _ ha with hl | hr | hs
    · exact Or.inr (Or.inl hl)
    · exact Or.inr (Or.inr (Or.inl hr))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hs)))

end StrongAdditivity
