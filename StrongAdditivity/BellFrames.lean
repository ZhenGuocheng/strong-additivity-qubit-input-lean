import StrongAdditivity.ThreeFrames
import StrongAdditivity.SchmidtMate
import StrongAdditivity.RankOne

/-! # Changing both Schmidt bases by the same real orthogonal matrix -/

noncomputable section
namespace StrongAdditivity.RankThree
open QIT Matrix
open scoped ComplexOrder

def R : CMatrix Tri := !![invRoot 2,0,invRoot 2; 0,1,0; invRoot 2,0,-invRoot 2]

theorem R_real (a i : Tri) : star (R a i) = R a i := by
  fin_cases a <;> fin_cases i <;> simp [R]

theorem R_transpose : Rᵀ = R := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem R_adjoint : Rᴴ = R := by
  ext i j
  rw [Matrix.conjTranspose_apply,R_real]
  exact congrArg (fun M : CMatrix Tri => M i j) R_transpose

theorem R_square : R * R = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [R,Matrix.one_apply,Tri,Fin.sum_univ_succ] <;> ring_nf <;> norm_num [invRoot_sq]

variable {A : Type} [Fintype A] [DecidableEq A]

def rotate (T : ReferenceIsometry Tri A) : ReferenceIsometry Tri A where
  matrix := T.matrix * R
  isometry := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc T.matrixᴴ,T.isometry,
      Matrix.one_mul,R_adjoint,R_square]

theorem rotate_frame (T : ReferenceIsometry Tri A) : frameState (rotate T) = frameState T := by
  apply State.ext
  rw [frame_matrix,frame_matrix]
  simp only [rotate,Matrix.conjTranspose_mul,R_adjoint,← Matrix.mul_assoc,
    Matrix.mul_assoc T.matrix R R,R_square,Matrix.mul_one]

theorem rotate_column (T : ReferenceIsometry Tri A) (i : Tri) :
    (columnKet (rotate T) i).amp = T.matrix *ᵥ (fun a => R a i) := by
  funext a
  rw [column_amp]
  rfl

theorem bell_mate (i : Tri) :
    schmidtMate V W (columnKet (rotate W) i).amp = (columnKet (rotate V) i).amp := by
  have h : star (fun a => R a i) = fun a => R a i := funext fun a => R_real a i
  rw [rotate_column,schmidtMate_coord,h,rotate_column]

theorem bell_decomposition : (rotate V).applyPureVector (coherent (rotate W)) = ζ := by
  apply ket_ext
  have h : coeff ((rotate V).applyPureVector (coherent (rotate W))).amp = coeff ζ.amp := by
    rw [ζ,coherent_coeff,coherent_coeff]
    change _ • (V.matrix * R * (W.matrix * R)ᵀ) = _
    rw [Matrix.transpose_mul,R_transpose,← Matrix.mul_assoc,
      Matrix.mul_assoc V.matrix R R,R_square,Matrix.mul_one]
  funext ⟨a,b⟩
  exact congrArg (fun M : Matrix (Q × E) (Q × Q) ℂ => M a b) h

end StrongAdditivity.RankThree
