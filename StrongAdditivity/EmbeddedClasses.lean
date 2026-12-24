import StrongAdditivity.RankMaxima
import StrongAdditivity.SupportForms

/-! # The two sufficient conditions contained in Theorem 1B -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {B E : Type} [Fintype B] [Fintype E] {K : Submodule ℂ (B × E → ℂ)}

theorem upperRank_of_local_dimension (K : Submodule ℂ (B × E → ℂ))
    (h : Fintype.card B ≤ 2 ∨ Fintype.card E ≤ 2) : upperRank K ≤ 2 := by
  refine (upperRank_le K 2).mpr fun v _ => ?_
  rcases h with h | h
  · exact (coeff v).rank_le_card_height.trans h
  · exact (coeff v).rank_le_card_width.trans h

omit [Fintype B] in
/-- The two summands factor through the coordinate space of dimension two. -/
theorem upperRank_of_cross (h : RankSpace.Cross (supportMatrix K)) : upperRank K ≤ 2 := by
  obtain ⟨l,r,h⟩ := h
  refine (upperRank_le K 2).mpr fun v hv => ?_
  obtain ⟨m,s,he⟩ := h ⟨v,hv⟩
  let L : Matrix B (Fin 2) ℂ := Matrix.of fun i => ![l i,m i]
  let R : Matrix (Fin 2) E ℂ := Matrix.of ![s,r]
  have hf : coeff v = L * R := by
    ext i j
    rw [Matrix.mul_apply,Fin.sum_univ_two]
    exact he i j
  rw [schmidtRank,hf]
  exact (Matrix.rank_mul_le_left _ _).trans (L.rank_le_card_width.trans (Fintype.card_fin 2).le)

theorem UnitaryCross.upperRank_le_two [DecidableEq B] [DecidableEq E]
    (h : UnitaryCross K) : upperRank K ≤ 2 :=
  upperRank_of_cross h.cross

end StrongAdditivity
