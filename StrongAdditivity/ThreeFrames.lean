import StrongAdditivity.QutritFrames
import StrongAdditivity.UniformFrame

/-! # Two orthonormal triples for the rank-three counterexample -/

noncomputable section
namespace StrongAdditivity.RankThree
open QIT Matrix
open scoped ComplexOrder

abbrev Q := Fin 2
abbrev E := Fin 4

/-- On BE, the two nonzero components in column i occur at (0,i) and (1,i+1). -/
def leftBasis : Tri → Matrix Q E ℂ :=
  ![!![3 * invRoot 3 / 2,0,0,0; 0,1/2,0,0],
    !![0,invRoot 2,0,0; 0,0,invRoot 2,0],
    !![0,0,1/2,0; 0,0,0,3 * invRoot 3 / 2]]

/-- The symmetric two-qubit basis in increasing Hamming weight. -/
def rightBasis : Tri → CMatrix Q :=
  ![!![1,0; 0,0], !![0,invRoot 2; invRoot 2,0], !![0,0; 0,1]]

set_option maxHeartbeats 1000000 in
theorem left_inner (i j : Tri) :
    hsInner (leftBasis i) (leftBasis j) = (1 : CMatrix Tri) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [leftBasis,hsInner_apply,Q,E,Fin.sum_univ_succ,Matrix.one_apply,star_mul',map_ofNat] <;>
    ring_nf <;> norm_num [invRoot_sq]

set_option maxHeartbeats 800000 in
theorem right_inner (i j : Tri) :
    hsInner (rightBasis i) (rightBasis j) = (1 : CMatrix Tri) i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [rightBasis,hsInner_apply,Q,Fin.sum_univ_succ,Matrix.one_apply]
  ring_nf
  norm_num [invRoot_sq]

def V : ReferenceIsometry Tri (Q × E) := isometryOfFrame leftBasis left_inner
def W : ReferenceIsometry Tri (Q × Q) := isometryOfFrame rightBasis right_inner

theorem V_entry (b : Q) (e : E) (i : Tri) : V.matrix (b,e) i = leftBasis i b e := rfl
theorem W_entry (d f : Q) (i : Tri) : W.matrix (d,f) i = rightBasis i d f := rfl

def ζ := V.applyPureVector (coherent W)

theorem marginal_BE : ζ.state.marginalA = frameState V := by
  rw [ζ,apply_left,coherent_left]
  rfl

theorem marginal_DF : ζ.state.marginalB = frameState W := by
  rw [ζ,apply_right,coherent_right]

theorem rank_three : ζ.state.marginalA.matrix.rank = 3 ∧ ζ.state.marginalB.matrix.rank = 3 := by
  rw [marginal_BE,marginal_DF,frame_rank,frame_rank]
  exact ⟨rfl,rfl⟩

end StrongAdditivity.RankThree
