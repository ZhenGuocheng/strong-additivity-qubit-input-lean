import StrongAdditivity.ThreeFrames

/-! # The six unit eigenvectors of the Pauli matrices -/

noncomputable section
namespace StrongAdditivity.RankThree
open QIT Matrix
open scoped ComplexOrder

/-- Pauli matrices in the order X, Y, Z. -/
def sigma : Tri → CMatrix Q :=
  ![!![0,1; 1,0], !![0,-Complex.I; Complex.I,0], !![1,0; 0,-1]]

def v : Tri → Q → Q → ℂ :=
  ![![![invRoot 2,invRoot 2], ![invRoot 2,-invRoot 2]],
    ![![invRoot 2,Complex.I * invRoot 2], ![invRoot 2,-Complex.I * invRoot 2]],
    ![![1,0], ![0,1]]]

theorem v_unit (i : Tri) (a : Q) : (rankOneMatrix (v i a)).trace = 1 := by
  rw [rankOneMatrix_trace]
  fin_cases i <;> fin_cases a <;>
    norm_num [v,dotProduct,Q,Fin.sum_univ_succ,star_mul'] <;>
    ring_nf <;> norm_num [invRoot_sq,Complex.I_sq]

def pauliKet (p : Tri × Q) : PureVector Q := ⟨v p.1 p.2,v_unit _ _⟩

theorem pauli_eigen (i : Tri) (a : Q) :
    sigma i *ᵥ (pauliKet (i,a)).amp = (![1,-1] a : ℂ) • (pauliKet (i,a)).amp := by
  funext d
  fin_cases i <;> fin_cases a <;> fin_cases d <;>
    norm_num [sigma,pauliKet,v,Matrix.mulVec,dotProduct,Q,Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [Complex.I_sq]

set_option maxHeartbeats 1200000 in
theorem pauli_matrix (i : Tri) (a : Q) : (pauliKet (i,a)).state.matrix =
    (1/2 : ℂ) • ((1 : CMatrix Q) + (![1,-1] a : ℂ) • sigma i) := by
  ext d f
  fin_cases i <;> fin_cases a <;> fin_cases d <;> fin_cases f <;>
    norm_num [PureVector.state_matrix_apply,pauliKet,v,sigma,Matrix.one_apply,star_mul'] <;>
    ring_nf <;> norm_num [invRoot_sq,Complex.I_sq] <;> ring

end StrongAdditivity.RankThree
