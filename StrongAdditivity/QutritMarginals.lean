import StrongAdditivity.QutritSpaces
import StrongAdditivity.UniformFrame

/-! # One-channel and environment outputs at the two frames -/

noncomputable section
namespace StrongAdditivity.Qutrit
open QIT Matrix
open scoped ComplexOrder

variable {I B E : Type} [Fintype I] [DecidableEq I]
  [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

theorem column_matrix (V : ReferenceIsometry I (B × E)) (i : I) :
    coeff (columnKet V i).amp = columns V i := by
  ext b e
  exact column_amp V i (b,e)

theorem column_output (V : ReferenceIsometry I (B × E)) (i : I) :
    V.outputChannel.applyState (basisKet i).state = (columnKet V i).state.marginalA := by
  rw [columnKet,liftKet_state,output_eq_left]

def complement (V : ReferenceIsometry I (B × E)) : ReferenceIsometry I (E × B) :=
  V.reindexOutput (Equiv.prodComm B E)

theorem complement_state (V : ReferenceIsometry I (B × E)) (ρ : State I) :
    liftState (complement V) ρ = flip (liftState V ρ) :=
  State.ext (V.reindexOutput_map (Equiv.prodComm B E) ρ.matrix)

theorem column_environment (V : ReferenceIsometry I (B × E)) (i : I) :
    (complement V).outputChannel.applyState (basisKet i).state = (columnKet V i).state.marginalB := by
  rw [output_eq_left,complement_state,flip_left,columnKet,liftKet_state]

def leftFirst : Fin 2 → CMatrix Tri :=
  ![(3 : ℂ)⁻¹ • 1, !![2/3,1/3,0; 1/3,1/3,0; 0,0,0]]

def rightFirst : Fin 2 → CMatrix Tri :=
  ![(3 : ℂ)⁻¹ • 1, !![0,0,0; 0,1/3,1/3; 0,1/3,2/3]]

def leftSecond : Tri → Tri → ℝ :=
  ![![1/5,4/5,0], ![1/10,0,9/10], ![0,4/13,9/13]]

def rightSecond : Tri → Tri → ℝ :=
  ![![4/5,1/5,0], ![9/10,0,1/10], ![0,9/13,4/13]]

set_option maxHeartbeats 1800000 in
theorem first_left (i : Fin 2) :
    (columnKet first i).state.marginalA.matrix = leftFirst i := by
  rw [pure_left,column_matrix,first_columns]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [firstBasis,leftFirst,Matrix.one_apply,
      Tri,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [invRoot_sq]

set_option maxHeartbeats 1800000 in
theorem first_right (i : Fin 2) :
    (columnKet first i).state.marginalB.matrix = rightFirst i := by
  rw [pure_right,column_matrix,first_columns]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [firstBasis,rightFirst,Matrix.one_apply,
      Tri,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [invRoot_sq]

set_option maxHeartbeats 1800000 in
theorem second_left (i : Tri) :
    (columnKet second i).state.marginalA.matrix = realDiag (leftSecond i) := by
  rw [pure_left,column_matrix,second_columns]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [secondBasis,leftSecond,realDiag,Matrix.diagonal_apply,
      Tri,Matrix.mul_apply,Fin.sum_univ_succ,map_ofNat] <;>
    ring_nf <;> norm_num [invRoot_sq]

set_option maxHeartbeats 1800000 in
theorem second_right (i : Tri) :
    (columnKet second i).state.marginalB.matrix = realDiag (rightSecond i) := by
  rw [pure_right,column_matrix,second_columns]
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [secondBasis,rightSecond,realDiag,Matrix.diagonal_apply,
      Tri,Matrix.mul_apply,Fin.sum_univ_succ,map_ofNat] <;>
    ring_nf <;> norm_num [invRoot_sq]

end StrongAdditivity.Qutrit
