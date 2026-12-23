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

/-- The Schur complement of the leading block of the input partial transpose. -/
theorem triangular_schur (V : ReferenceIsometry (Fin 2) (Tri × Tri))
    (h : columns V 0 = invRoot 3 • (1 : CMatrix Tri))
    (hp : (pptMatrix V.outputChannel).PosSemidef) :
    (schurDifference (columns V 1)).PosSemidef := by
  let T := columns V 1
  let A : CMatrix Tri := (3 : ℂ)⁻¹ • (1 : CMatrix Tri)
  let U : CMatrix Tri := invRoot 3 • T
  let f : Tri ⊕ Tri → Fin 2 × Tri := Sum.elim (fun i => (0,i)) (fun i => (1,i))
  have hA : A.PosDef := by
    have hc : (3 : ℂ)⁻¹ = ((3 : ℝ)⁻¹ : ℝ) := by norm_num
    dsimp only [A]
    rw [hc, Complex.coe_smul]
    exact PosDef.one.smul (by norm_num)
  let _ := hA.isUnit.invertible
  have hi : A⁻¹ = (3:ℂ) • (1 : CMatrix Tri) := by
    apply Matrix.inv_eq_left_inv
    dsimp only [A]
    rw [Matrix.smul_mul,Matrix.one_mul,smul_smul,mul_inv_cancel₀ (by norm_num),one_smul]
  have hu : Uᴴ = invRoot 3 • Tᴴ := by rw [show U = invRoot 3 • T from rfl,
    Matrix.conjTranspose_smul,star_invRoot]
  have hb : (pptMatrix V.outputChannel).submatrix f f =
      Matrix.fromBlocks A U Uᴴ (T * Tᴴ) := by
    rw [hu]
    ext (i|i) (j|j)
    · exact (triangular_blocks V h i j).1
    · exact (triangular_blocks V h i j).2.1
    · exact (triangular_blocks V h i j).2.2.1
    · exact (triangular_blocks V h i j).2.2.2
  have hP := hp.submatrix f
  rw [hb,PosDef.fromBlocks₁₁ U _ hA,hi,hu] at hP
  have hU : invRoot 3 • Tᴴ * ((3 : ℂ) • (1 : CMatrix Tri)) * U = Tᴴ * T := by
    dsimp only [U]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [mul_left_comm, ← sq, invRoot_sq]
    norm_num
  rw [hU] at hP
  exact hP

theorem first_npt :
    ¬ (pptMatrix first.outputChannel).PosSemidef ∧
    ¬ (pptMatrix (complement first).outputChannel).PosSemidef := by
  constructor
  · intro h
    have hP := triangular_schur first first_identity h
    have hh := (hP.diag_nonneg (i := 2)).1
    rw [first_columns,schur_diagonals.1] at hh
    norm_num at hh
  · intro h
    have he : columns (complement first) 0 = invRoot 3 • (1 : CMatrix Tri) := by
      rw [complement_columns,first_columns,first_identity,transpose_smul,transpose_one]
    have hP := triangular_schur (complement first) he h
    have hh := (hP.diag_nonneg (i := 0)).1
    rw [complement_columns,first_columns,schur_diagonals.2] at hh
    norm_num at hh

theorem first_not_breaking :
    ¬ EntanglementBreaking first.outputChannel ∧
    ¬ EntanglementBreaking (complement first).outputChannel :=
  ⟨(not_breaking_of_npt _ first_npt.1).2,(not_breaking_of_npt _ first_npt.2).2⟩

end StrongAdditivity.Qutrit
