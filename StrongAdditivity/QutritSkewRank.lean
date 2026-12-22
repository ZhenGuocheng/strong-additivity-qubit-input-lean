import StrongAdditivity.SkewFrame
import StrongAdditivity.CrossWitness

/-! # Rigidity of ranks for three by three alternating matrices -/

noncomputable section
namespace StrongAdditivity.Qutrit
open QIT Matrix
open scoped ComplexOrder

theorem alternating_singular (H : CMatrix Tri) (hh : Hᵀ = -H) : H.det = 0 := by
  have h : H.det = (-H).det := (Matrix.det_transpose H).symm.trans (congrArg Matrix.det hh)
  rw [Matrix.det_neg,Fintype.card_fin] at h
  linear_combination h / 2

theorem rank_of_singular (M : CMatrix Tri) (hd : M.det = 0) : M.rank ≤ 2 := by
  by_contra! h
  have he : M.mulVecLin.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    exact M.rank_le_card_width.antisymm ((Fintype.card_fin 3).trans_le h)
  have hu : IsUnit M := Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp he)
  exact (M.isUnit_iff_isUnit_det.mp hu).ne_zero hd

theorem alternating_rank (H : CMatrix Tri) (hh : Hᵀ = -H) (hn : H ≠ 0) : H.rank = 2 := by
  refine (rank_of_singular H (alternating_singular H hh)).antisymm ?_
  obtain ⟨i,j,hij⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra! he
    exact hn (Matrix.ext he)
  let f : Fin 2 → Tri := ![i,j]
  have hji : H j i = -H i j := congrArg (fun M : CMatrix Tri => M i j) hh
  have hd : (H.submatrix f f).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change H i i * H j j - H i j * H j i ≠ 0
    rw [skew_zero hh i,hji,zero_mul,mul_neg,sub_neg_eq_add,zero_add]
    exact mul_ne_zero hij hij
  have hr := H.rank_submatrix_le f f
  rwa [Matrix.rank_of_det_ne_zero hd,Fintype.card_fin] at hr

theorem scaled_rank (d : Tri → ℝ) (hd : ∀ i, 0 < d i) (H : CMatrix Tri) :
    (realDiag d * H).rank = H.rank := by
  apply Matrix.rank_mul_eq_right_of_det_ne_zero
  rw [realDiag,Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Complex.ofReal_ne_zero.mpr (hd i).ne'

theorem scaled_alternating_rank (d : Tri → ℝ) (hd : ∀ i, 0 < d i) {v : Tri × Tri → ℂ}
    (hv : v ≠ 0) (H : CMatrix Tri) (hh : Hᵀ = -H) (he : coeff v = realDiag d * H) :
    schmidtRank v = 2 := by
  have hn : H ≠ 0 := by
    intro hz
    rw [hz,Matrix.mul_zero] at he
    apply hv
    funext p
    exact congrArg (fun M => M p.1 p.2) he
  rw [schmidtRank,he,scaled_rank d hd,alternating_rank H hh hn]

/-- Local basis changes cannot put a constant rank-two space of dimension
three into the union of one row and one column. -/
theorem excludes_cross (K : Submodule ℂ (Tri × Tri → ℂ)) (hd : Module.finrank ℂ K = 3)
    (h : ∀ v ∈ K, v ≠ 0 → schmidtRank v = 2) : ¬ RankSpace.Cross (supportMatrix K) := by
  intro hc
  obtain ⟨v,hv,hn,hr⟩ := cross_rank_one K hd hc
  rw [h v hv hn] at hr
  contradiction

end StrongAdditivity.Qutrit
