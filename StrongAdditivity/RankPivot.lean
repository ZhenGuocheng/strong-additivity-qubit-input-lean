import StrongAdditivity.RankMinor

/-! # Choosing two pivot rows and dual columns -/

noncomputable section
namespace StrongAdditivity.RankSpace
open Matrix

variable {T I J : Type} [AddCommGroup T] [Module ℂ T] [Fintype I] [Fintype J]

theorem minor_two {A : Matrix I J ℂ} (h : 1 < A.rank) :
    ∃ i k j l, A i j * A k l - A i l * A k j ≠ 0 := by
  have hn : ∃ i j, A i j ≠ 0 := by
    by_contra! hn
    have he : A = 0 := Matrix.ext hn
    rw [he, Matrix.rank_zero] at h
    omega
  obtain ⟨i,j,hij⟩ := hn
  by_contra! hall
  let u : I → ℂ := fun k => A k j / A i j
  let v : J → ℂ := fun l => A i l
  have he : A = Matrix.vecMulVec u v := by
    ext k l
    change A k l = A k j / A i j * A i l
    field_simp
    linear_combination hall i k j l
  rw [he] at h
  exact not_lt.mpr (Matrix.rank_vecMulVec_le u v) h

variable (M : T →ₗ[ℂ] Matrix I J ℂ)

theorem entry_unit [DecidableEq I] [DecidableEq J] (z : T) (i : I) (j : J) :
    entry M (Pi.single i 1) (Pi.single j 1) z = M z i j := by
  change Pi.single i 1 ⬝ᵥ (M z *ᵥ Pi.single j 1) = _
  rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]
  rfl

theorem entry_smul_left (l : I → ℂ) (r : J → ℂ) (z : T) (a : ℂ) :
    entry M (a • l) r z = a * entry M l r z := by
  exact smul_dotProduct _ _ _

theorem entry_smul_right (l : I → ℂ) (r : J → ℂ) (z : T) (a : ℂ) :
    entry M l (a • r) z = a * entry M l r z := by
  change l ⬝ᵥ (M z *ᵥ a • r) = _
  rw [Matrix.mulVec_smul, dotProduct_smul]
  rfl

theorem entry_sub_left (l m : I → ℂ) (r : J → ℂ) (z : T) :
    entry M (l - m) r z = entry M l r z - entry M m r z :=
  sub_dotProduct _ _ _

theorem entry_sub_right (l : I → ℂ) (r s : J → ℂ) (z : T) :
    entry M l (r - s) z = entry M l r z - entry M l s z := by
  change l ⬝ᵥ (M z *ᵥ (r - s)) = _
  rw [Matrix.mulVec_sub, dotProduct_sub]
  rfl

theorem has_pivot {w : T} (h : 1 < (M w).rank) : Nonempty (Pivot M) := by
  classical
  obtain ⟨i,k,j,l,h₀⟩ := minor_two h
  let d := M w i j * M w k l - M w i l * M w k j
  have hd : d ≠ 0 := h₀
  let R : J → ℂ := Pi.single j 1
  let S : J → ℂ := Pi.single l 1
  refine ⟨⟨w, Pi.single i 1, Pi.single k 1, d⁻¹ • (M w k l • R - M w k j • S),
    d⁻¹ • (M w i j • S - M w i l • R), ?_, ?_, ?_, ?_⟩⟩
  all_goals
    simp only [R, S, entry_smul_right, entry_sub_right, entry_unit]
    field_simp
    simp only [d] <;> ring

end StrongAdditivity.RankSpace
