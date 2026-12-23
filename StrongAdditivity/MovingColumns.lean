import StrongAdditivity.PlaneBlock
import StrongAdditivity.SkewOrbit

/-! # The moving and fixed columns of the regularized real Gram matrix -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

def columns (x y : Fin 3 → ℝ) : RMat :=
  !![0,y 2,-x 0; -x 1,0,y 0; y 1,-x 2,0]

def gram (x y : Fin 3 → ℝ) (ε : ℝ) : RMat :=
  (∑ i, atom i (x i) (y i)) + ε • (1 : RMat)

variable {x y : Fin 3 → ℝ} {ε : ℝ} {H Y : RMat}

theorem columns_eq (x y : Fin 3 → ℝ) (ε : ℝ) :
    gram x y ε = columns x y * (columns x y)ᵀ + ε • (1 : RMat) := by
  unfold gram
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_three,columns,atom,planeBlock,Matrix.single_apply] <;>
    ring

theorem gram_pos (x y : Fin 3 → ℝ) (hε : 0 < ε) : (gram x y ε).PosDef := by
  rw [columns_eq]
  exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose _)
    (Matrix.PosDef.one.smul hε)

theorem gram_real (x y : Fin 3 → ℝ) (ε : ℝ) :
    toC (gram x y ε) = toC (columns x y) * (toC (columns x y))ᴴ + ε • (1 : CMat) := by
  rw [columns_eq]
  simp

theorem gram_complex_pos (x y : Fin 3 → ℝ) (hε : 0 < ε) :
    (toC (gram x y ε)).PosDef := by
  rw [gram_real]
  exact Matrix.PosDef.posSemidef_add (Matrix.posSemidef_self_mul_conjTranspose _)
    (Matrix.PosDef.one.smul hε)

theorem gram_cross (x y : Fin 3 → ℝ) (ε : ℝ) (i : Fin 3) :
    gram x y ε i (i+1) = -(x i * y i) := by
  rw [columns_eq, Matrix.add_apply, Matrix.mul_apply]
  fin_cases i <;>
    norm_num [Fin.sum_univ_three,columns,Matrix.one_apply,mul_comm]

theorem gram_negative (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (ε : ℝ) :
    NegativeOff (gram x y ε) := by
  have hs : (gram x y ε)ᵀ = gram x y ε := by
    rw [columns_eq]
    simp
  have hc : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1 := by decide
  intro i j hij
  rcases hc i j hij with rfl | rfl
  · rw [gram_cross]
    exact neg_neg_of_pos (mul_pos (hx _) (hy _))
  · rw [← Matrix.transpose_apply (gram x y ε), hs, gram_cross]
    exact neg_neg_of_pos (mul_pos (hx _) (hy _))

theorem gram_pair (x y : Fin 3 → ℝ) (ε : ℝ) (X Y : RMat) :
    pair X (gram x y ε * Y) =
      (∑ i, pair X (atom i (x i) (y i) * Y)) + ε * pair X Y := by
  simp only [gram,Fin.sum_univ_three,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
    pair_add,pair_smul]

end Six

end StrongAdditivity
