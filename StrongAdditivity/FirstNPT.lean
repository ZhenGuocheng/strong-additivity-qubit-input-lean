import StrongAdditivity.BreakingTest
import StrongAdditivity.QutritMarginals

/-! # Negative partial transposes for the triangular example -/

noncomputable section
namespace StrongAdditivity.Qutrit
open QIT Matrix
open scoped ComplexOrder

theorem complement_columns {A B E : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] [Fintype E] [DecidableEq E] (V : ReferenceIsometry A (B × E)) (i : A) :
    columns (complement V) i = (columns V i)ᵀ := rfl

theorem first_identity : firstBasis 0 = invRoot 3 • (1 : CMatrix Tri) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [firstBasis,Matrix.one_apply]

/-- Four blocks of the input partial transpose. -/
theorem triangular_blocks (V : ReferenceIsometry (Fin 2) (Tri × Tri))
    (h : columns V 0 = invRoot 3 • (1 : CMatrix Tri)) (i j : Tri) :
    let P := pptMatrix V.outputChannel
    let T := columns V 1
    P (0,i) (0,j) = ((3:ℂ)⁻¹ • (1 : CMatrix Tri)) i j ∧
    P (0,i) (1,j) = invRoot 3 * T i j ∧
    P (1,i) (0,j) = invRoot 3 * Tᴴ i j ∧
    P (1,i) (1,j) = (T * Tᴴ) i j := by
  dsimp only
  simp only [ppt_entry,h,Matrix.conjTranspose_smul,star_invRoot,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_apply,smul_eq_mul]
  norm_num [← mul_assoc,← sq (invRoot 3),invRoot_sq]

def schurDifference (T : CMatrix Tri) := T * Tᴴ - Tᴴ * T

theorem schur_diagonals :
    schurDifference (firstBasis 1) 2 2 = -2/3 ∧
    schurDifference (firstBasis 1)ᵀ 0 0 = -2/3 := by
  simp only [schurDifference,Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.transpose_apply]
  constructor <;> norm_num [firstBasis,Tri,Fin.sum_univ_succ] <;>
    ring_nf <;> norm_num [invRoot_sq]

def triangularTest : CMatrix Tri := !![1/3,0,1/3; 0,1/3,1/3; 1/3,1/3,0]

theorem triangular_negative : ¬ triangularTest.PosSemidef := by
  intro h
  let v : Tri → ℂ := ![-1,-1,1]
  have he : star v ⬝ᵥ triangularTest *ᵥ v = -2/3 := by
    norm_num [v,triangularTest,Matrix.mulVec,dotProduct,Tri,Fin.sum_univ_succ]
  have hn := (Complex.nonneg_iff.mp (h.dotProduct_mulVec_nonneg v)).1
  rw [he] at hn
  norm_num at hn

def firstIndices : Tri → Fin 2 × Tri := ![(0,0),(0,1),(1,2)]
def firstComplementIndices : Tri → Fin 2 × Tri := ![(0,1),(0,2),(1,0)]

set_option maxHeartbeats 900000 in
theorem first_minor :
    (pptMatrix first.outputChannel).submatrix firstIndices firstIndices =
      triangularTest := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [firstIndices,triangularTest,ppt_entry,first_columns,firstBasis,
      Matrix.mul_apply,Tri,Fin.sum_univ_succ] <;> ring_nf <;> norm_num [invRoot_sq]

set_option maxHeartbeats 900000 in
theorem first_complement_minor :
    (pptMatrix (complement first).outputChannel).submatrix firstComplementIndices firstComplementIndices =
      triangularTest := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    norm_num [firstComplementIndices,triangularTest,ppt_entry,complement_columns,first_columns,firstBasis,
      Matrix.mul_apply,Tri,Fin.sum_univ_succ] <;> ring_nf <;> norm_num [invRoot_sq]

theorem first_npt :
    ¬ (pptMatrix first.outputChannel).PosSemidef ∧
    ¬ (pptMatrix (complement first).outputChannel).PosSemidef := by
  constructor
  · intro h
    exact triangular_negative (first_minor ▸ h.submatrix firstIndices)
  · intro h
    exact triangular_negative (first_complement_minor ▸ h.submatrix firstComplementIndices)

theorem first_not_breaking :
    ¬ EntanglementBreaking first.outputChannel ∧
    ¬ EntanglementBreaking (complement first).outputChannel :=
  ⟨(not_breaking_of_npt _ first_npt.1).2,(not_breaking_of_npt _ first_npt.2).2⟩

end StrongAdditivity.Qutrit
