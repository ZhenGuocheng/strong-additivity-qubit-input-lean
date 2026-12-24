import StrongAdditivity.AlternatingSupports
import StrongAdditivity.ReducedSupports

/-! # Full left and right supports for every positive diagonal scaling -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Qutrit

variable {d : Tri → ℝ}

theorem scaledSpace_edge (d : Tri → ℝ) (i j : Tri) (hne : j ≠ i) :
    ∃ z : scaledSpace d,
      (coeff z.val).col j = (d i : ℂ) • Pi.single i 1 ∧
      (coeff z.val)ᵀ.col j = (-(d j : ℂ)) • Pi.single i 1 := by
  let H : CMatrix Tri := single i j 1 - single j i 1
  have hh : Hᵀ = -H := by
    unfold H
    rw [Matrix.transpose_sub,Matrix.transpose_single,Matrix.transpose_single,neg_sub]
  let v : Tri × Tri → ℂ := fun p => (realDiag d * H) p.1 p.2
  have he : coeff v = realDiag d * H := rfl
  refine ⟨⟨v,(mem_scaledSpace d v).mpr ⟨H,hh,he⟩⟩,?_⟩
  change (coeff v).col j = _ ∧ (coeff v)ᵀ.col j = _
  rw [he]
  constructor <;> funext k <;> by_cases hk : k = i
  all_goals
    · first | (subst k; simp [Matrix.col,realDiag,Matrix.diagonal_mul,H,hne,hne.symm])
            | simp [Matrix.col,realDiag,Matrix.diagonal_mul,H,hne.symm,
                hk,Ne.symm hk]

theorem fullRange_of_columns {T : Type} (M : T → CMatrix Tri)
    (h : ∀ i : Tri, ∃ (z : T) (j : Tri) (a : ℂ), a ≠ 0 ∧ (M z).col j = a • Pi.single i 1) :
    FullRange M := by
  intro S hs
  have hb (i : Tri) : Pi.single i (1 : ℂ) ∈ S := by
    obtain ⟨z,j,a,ha,he⟩ := h i
    have hv : a • Pi.single i (1 : ℂ) ∈ S := by
      refine hs z ⟨Pi.single j 1,?_⟩
      rw [Matrix.mulVecLin_apply,Matrix.mulVec_single_one,he]
    simpa only [inv_smul_smul₀ ha] using S.smul_mem a⁻¹ hv
  apply top_unique
  intro v _
  rw [pi_eq_sum_univ' v]
  exact S.sum_mem fun i _ => S.smul_mem _ (hb i)

theorem scaledSpace_reduced (hd : ∀ i, 0 < d i) : Reduced (scaledSpace d) := by
  constructor
  · apply fullRange_of_columns
    intro i
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨z,hl,_⟩ := scaledSpace_edge d i j hj
    exact ⟨z,j,_,Complex.ofReal_ne_zero.mpr (hd i).ne',hl⟩
  · apply fullRange_of_columns
    intro i
    obtain ⟨j,hj⟩ := exists_ne i
    obtain ⟨z,_,hr⟩ := scaledSpace_edge d i j hj
    exact ⟨z,j,_,neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (hd j).ne'),hr⟩

end Qutrit

end StrongAdditivity
