import StrongAdditivity.QutritFrames
import StrongAdditivity.QutritSkewRank
import StrongAdditivity.RankAlternating

/-! # The scaled alternating image and its nonzero elements -/

noncomputable section
namespace StrongAdditivity.Qutrit
open QIT Matrix
open scoped ComplexOrder

def alternatingPart (z : Tri → ℂ) :=
  RankSpace.skew (-(invRoot 5 * z 0)) (invRoot 13 * z 2) (-(invRoot 10 * z 1))

theorem second_action (z : Tri → ℂ) :
    coeff (second.matrix *ᵥ z) = realDiag scales * alternatingPart z := by
  ext i j
  rw [realDiag,Matrix.diagonal_mul]
  fin_cases i <;> fin_cases j <;>
    norm_num [coeff,second,isometryOfFrame,Matrix.mulVec,dotProduct,Tri,Fin.sum_univ_succ,
      secondBasis,scales,alternatingPart,RankSpace.skew] <;> ring

theorem alternating_surjective (H : CMatrix Tri) (hh : Hᵀ = -H) :
    ∃ z, alternatingPart z = H := by
  refine ⟨![H 0 1 / invRoot 5,H 0 2 / invRoot 10,H 1 2 / invRoot 13],?_⟩
  have hs (i j : Tri) : H j i = -H i j := congrArg (fun M : CMatrix Tri => M i j) hh
  have hx {n : ℕ} (hn : 0 < n) (w : ℂ) : invRoot n * (w / invRoot n) = w := by
    exact mul_div_cancel₀ w (invRoot_ne hn)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [alternatingPart,RankSpace.skew,hx (n := 5) (by decide),
      hx (n := 10) (by decide),hx (n := 13) (by decide),hs 0 1,hs 0 2,hs 1 2,skew_zero hh]

theorem second_space (v : Tri × Tri → ℂ) :
    v ∈ imageSpace second ⊤ ↔ ∃ H : CMatrix Tri, Hᵀ = -H ∧ coeff v = realDiag scales * H := by
  rw [mem_imageSpace]
  constructor
  · rintro ⟨z,_,rfl⟩
    exact ⟨alternatingPart z,RankSpace.skew_transpose _ _ _,second_action z⟩
  · rintro ⟨H,hh,he⟩
    obtain ⟨z,rfl⟩ := alternating_surjective H hh
    refine ⟨z,Submodule.mem_top,?_⟩
    have h := (second_action z).trans he.symm
    funext p
    exact congrArg (fun M => M p.1 p.2) h

theorem constant_rank (v : Tri × Tri → ℂ) (hv : v ∈ imageSpace second ⊤) (hn : v ≠ 0) :
    schmidtRank v = 2 := by
  obtain ⟨H,hh,he⟩ := (second_space v).mp hv
  exact scaled_alternating_rank scales scales_pos hn H hh he

theorem second_singular (v : Tri × Tri → ℂ) (hv : v ∈ imageSpace second ⊤) :
    (coeff v).det = 0 := by
  obtain ⟨H,hh,he⟩ := (second_space v).mp hv
  rw [he,Matrix.det_mul,alternating_singular H hh,mul_zero]

theorem second_upper : UpperRankLE (imageSpace second ⊤) 2 :=
  fun v hv => rank_of_singular _ (second_singular v hv)

theorem first_invertible : IsUnit (firstBasis 0) := by
  rw [Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero,Matrix.det_fin_three]
  norm_num [firstBasis,invRoot_ne (n := 3) (by decide)]

theorem first_upper : UpperRankLE (imageSpace first ⊤) 3 :=
  fun v _ => (coeff v).rank_le_card_height.trans (Fintype.card_fin 3).le

end StrongAdditivity.Qutrit
