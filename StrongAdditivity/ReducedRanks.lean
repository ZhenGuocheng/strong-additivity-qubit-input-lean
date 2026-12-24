import StrongAdditivity.CommonLine
import StrongAdditivity.ReducedSpace
import StrongAdditivity.RankMaxima

/-! # The maximum rank in the reduced case of Lemma S2 -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open RankSpace
variable {I J T : Type} [Fintype I] [Fintype J]

theorem RankSpace.CommonLine.dimension {M : T → Matrix I J ℂ} (hc : CommonLine M)
    (hf : FullRange M) : Fintype.card I ≤ 1 := by
  obtain ⟨u,h⟩ := hc
  let P : Matrix I Unit ℂ := Matrix.of fun i _ => u i
  have he : P.mulVecLin.range = ⊤ := by
    apply hf
    intro z
    obtain ⟨v,he⟩ := h z
    let R : Matrix Unit J ℂ := Matrix.of fun _ => v
    have hv : M z = P * R := by
      ext i j
      simp [he,P,R,Matrix.mul_apply,vecMulVec_apply]
    rw [hv,Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have hb : Module.finrank ℂ P.mulVecLin.range ≤ Fintype.card Unit := P.rank_le_card_width
  rw [he,finrank_top,Module.finrank_pi,Fintype.card_unit] at hb
  exact hb

theorem Reduced.upper_two {K : Submodule ℂ (I × J → ℂ)} (h : Reduced K)
    (hi : 2 ≤ Fintype.card I) (hj : 2 ≤ Fintype.card J) (hu : UpperRankLE K 2) :
    upperRank K = 2 := by
  refine ((upperRank_le _ _).mpr hu).antisymm ?_
  by_contra! hl
  have hr : UpperRankLE K 1 := (upperRank_le _ _).mp (Nat.le_of_lt_succ hl)
  rcases upper_one_dichotomy K hr with hc|hc
  · have := hc.dimension h.1
    omega
  · have := hc.dimension h.2
    omega

end StrongAdditivity
