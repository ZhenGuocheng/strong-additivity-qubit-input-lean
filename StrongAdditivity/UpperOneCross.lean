import StrongAdditivity.Classification

/-! # A common row and column at upper rank one -/

noncomputable section
namespace StrongAdditivity.RankSpace
open Matrix

variable {I J : Type} [Fintype I] [Fintype J]

omit [Fintype I] in
theorem minor_zero {M : Matrix I J ℂ} (hr : M.rank ≤ 1) (a i : I) (b j : J) :
    M a b * M i j - M a j * M i b = 0 := by
  let rows : Fin 2 → I := ![a,i]
  let cols : Fin 2 → J := ![b,j]
  have hd : (M.submatrix rows cols).det = 0 := by
    by_contra hn
    have h := (M.rank_submatrix_le rows cols).trans hr
    rw [Matrix.rank_of_det_ne_zero hn,Fintype.card_fin] at h
    omega
  rw [Matrix.det_fin_two] at hd
  exact hd

omit [Fintype I] in
theorem upper_one_cross (K : Submodule ℂ (I × J → ℂ)) (hu : UpperRankLE K 1) :
    Cross (supportMatrix K) := by
  let M := supportMatrix K
  have minor (z : K) (a i : I) (b j : J) :
      M z a b * M z i j - M z a j * M z i b = 0 :=
    minor_zero (M := M z) (hu _ z.property) _ _ _ _
  by_cases he : ∃ (x : K) (a : I) (b : J), M x a b ≠ 0
  · obtain ⟨x,a,b,h⟩ := he
    refine ⟨fun i => M x i b,fun j => M x a j,fun z =>
      ⟨(fun i => M z i b / M x a b),
       (fun j => M z a j / M x a b - M z a b * M x a j / (M x a b)^2),?_⟩⟩
    intro i j
    have ht := minor (x+z) a i b j
    simp only [map_add,Matrix.add_apply] at ht
    change M z i j = _
    field_simp
    linear_combination M x a b * (ht - minor x a i b j - minor z a i b j)
      - M z a b * minor x a i b j
  · push Not at he
    refine ⟨0,0,fun z => ⟨0,0,?_⟩⟩
    intro i j
    simp [show supportMatrix K z i j = 0 from he z i j]

end StrongAdditivity.RankSpace
