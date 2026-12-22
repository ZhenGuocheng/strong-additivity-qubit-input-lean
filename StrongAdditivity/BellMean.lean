import StrongAdditivity.BellFrames
import StrongAdditivity.QutritMarginals

/-! # Equiprobable Bell outcomes and their mean entropy -/

noncomputable section
namespace StrongAdditivity.RankThree
open QIT Matrix
open scoped ComplexOrder

def bell : Tri → CMatrix Q :=
  ![!![invRoot 2,0; 0,invRoot 2],!![0,invRoot 2; invRoot 2,0],
    !![invRoot 2,0; 0,-invRoot 2]]

theorem bell_coeff (i : Tri) : coeff (columnKet (rotate W) i).amp = bell i := by
  ext d f
  change (columnKet (rotate W) i).amp (d,f) = _
  rw [rotate_column]
  fin_cases i <;> fin_cases d <;> fin_cases f <;>
    norm_num [Matrix.mulVec,dotProduct,Tri,Fin.sum_univ_succ,W_entry,R,bell,rightBasis]

theorem bell_mixed (i : Tri) :
    (columnKet (rotate W) i).state.marginalA = State.maximallyMixed Q := by
  apply State.ext
  rw [pure_left,bell_coeff,State.maximallyMixed_matrix]
  ext d f
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases d <;> fin_cases f <;>
    norm_num [bell,Q,Fin.sum_univ_succ,Matrix.one_apply] <;>
    ring_nf <;> norm_num [invRoot_sq]

theorem bell_entropy (i : Tri) : ent (columnKet (rotate W) i) = Real.log 2 := by
  rw [ent,bell_mixed,mixed_entropy]
  norm_num [Q]

theorem bell_measurement (i : Tri) :
    outcome (coherent (rotate W)) i = 1/3 ∧
    (branch (coherent (rotate W)) i).state = (columnKet (rotate W) i).state ∧
    ent (branch (coherent (rotate W)) i) = Real.log 2 := by
  rw [coherent_outcome,coherent_branch]
  refine ⟨?_,rfl,?_⟩
  · norm_num [Tri]
  · rw [ent,coherent_branch,bell_mixed,mixed_entropy]
    norm_num [Q]

theorem bell_average : retained (coherent (rotate W)) = Real.log 2 := by
  rw [coherent_retained]
  simp_rw [bell_entropy]
  exact Law.mean_const _ _

end StrongAdditivity.RankThree
