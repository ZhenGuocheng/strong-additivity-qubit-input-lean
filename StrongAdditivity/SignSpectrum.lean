import StrongAdditivity.QutritNoise
import StrongAdditivity.SixMatrix
import StrongAdditivity.DilationEntropy

/-! # Why replacing every off-diagonal entry by its modulus fails -/

noncomputable section
namespace StrongAdditivity.SignExample
open QIT Matrix

open Reflection
open scoped ComplexOrder

def M : CMatrix Tri := !![0,1,-1; -1,0,1; 1,-1,0]

def P : CMatrix Tri := !![0,1,1; 1,0,1; 1,1,0]

theorem gram_M : M * Mᴴ = !![2,-1,-1; -1,2,-1; -1,-1,2] := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Tri,Fin.sum_univ_succ,M]

theorem gram_P : P * Pᴴ = !![2,1,1; 1,2,1; 1,1,2] := by
  ext i j
  rw [Matrix.mul_apply]
  fin_cases i <;> fin_cases j <;> norm_num [Tri,Fin.sum_univ_succ,P]

theorem roots_M : (M * Mᴴ).charpoly.roots = ({3,3,0} : Multiset ℂ) := by
  apply Qutrit.three_roots
  intro z
  rw [gram_M]
  norm_num [Matrix.det_fin_three,Matrix.scalar_apply,Matrix.diagonal_apply]
  ring

theorem roots_P : (P * Pᴴ).charpoly.roots = ({4,1,1} : Multiset ℂ) := by
  apply Qutrit.three_roots
  intro z
  rw [gram_P]
  norm_num [Matrix.det_fin_three,Matrix.scalar_apply,Matrix.diagonal_apply]
  ring

theorem mass_M : hsSq M = 6 := by
  rw [hsSq,gram_M]
  norm_num [Matrix.trace,Tri,Fin.sum_univ_succ]

theorem mass_P : hsSq P = 6 := by
  rw [hsSq,gram_P]
  norm_num [Matrix.trace,Tri,Fin.sum_univ_succ]

theorem difference : matrixEntropy M - matrixEntropy P = 1/3 * Real.log (16/27) := by
  rw [matrixEntropy,matrixEntropy,mass_M,mass_P,G,G,
    spec_g (posSemidef_self_mul_conjTranspose M).isHermitian,
    spec_g (posSemidef_self_mul_conjTranspose P).isHermitian,
    spectralSum,spectralSum,roots_M,roots_P]
  norm_num [Multiset.insert_eq_cons,phi]
  rw [Real.log_div (by norm_num) (by norm_num),show (16:ℝ) = 4^2 by norm_num,
    show (27:ℝ) = 3^3 by norm_num,Real.log_pow,Real.log_pow]
  push_cast
  ring

theorem strict : matrixEntropy M < matrixEntropy P := by
  apply sub_neg.mp
  rw [difference]
  exact mul_neg_of_pos_of_neg (by norm_num) (Real.log_neg (by norm_num) (by norm_num))

end StrongAdditivity.SignExample
