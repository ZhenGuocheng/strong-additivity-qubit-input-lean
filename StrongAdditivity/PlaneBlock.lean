import StrongAdditivity.RealPairing

/-! # The two-coordinate block of a moving column -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

/-- The coordinates in cyclic order are i, i+1 and i+2. -/
theorem sum_cycle (f : Fin 3 → ℝ) (i : Fin 3) :
    ∑ j, f j = f i + f (i+1) + f (i+2) := by
  rw [Fin.sum_univ_three]
  fin_cases i <;> norm_num <;> ring

def planeBlock (i : Fin 3) (a b c : ℝ) : RMat :=
  single i i a + single (i+1) (i+1) b + single i (i+1) c + single (i+1) i c

theorem pair_single (X : RMat) (i j : Fin 3) (a : ℝ) :
    pair X (single i j a) = X i j * a := by
  simp [pair_sum, Matrix.single_apply, ite_and]

theorem pair_block (X : RMat) (i : Fin 3) (a b c : ℝ) :
    pair X (planeBlock i a b c) =
      X i i*a + X (i+1) (i+1)*b + X i (i+1)*c + X (i+1) i*c := by
  simp only [planeBlock,pair_add,pair_single]

theorem pair_blocks (X : RMat) (a b c : Fin 3 → ℝ) :
    pair X (∑ i, planeBlock i (a i) (b i) (c i)) = ∑ i,
      (X i i*a i + X (i+1) (i+1)*b i + X i (i+1)*c i + X (i+1) i*c i) := by
  simp only [Fin.sum_univ_three,pair_add,pair_block]

theorem planeBlock_symm (i : Fin 3) (a b c : ℝ) :
    (planeBlock i a b c)ᵀ = planeBlock i a b c := by
  simp only [planeBlock, Matrix.transpose_add, Matrix.transpose_single]
  abel

def atom (i : Fin 3) (x y : ℝ) := planeBlock i (x^2) (y^2) (-(x*y))

def rowMix (X : RMat) (i : Fin 3) (x y : ℝ) (l : Fin 3) := x * X i l - y * X (i+1) l

theorem pair_mul (X Y Z : RMat) : pair X (Z*Y) = pair (X*Yᵀ) Z := by
  rw [pair,pair,Matrix.transpose_mul,Matrix.transpose_transpose,
    ← Matrix.mul_assoc,Matrix.trace_mul_comm (Xᵀ*Z) Y,Matrix.mul_assoc]

theorem atom_pair (X Y : RMat) (i : Fin 3) (x y : ℝ) :
    pair X (atom i x y * Y) = ∑ l, rowMix X i x y l * rowMix Y i x y l := by
  rw [pair_mul, atom, pair_block]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold rowMix
  ring

end Six

end StrongAdditivity
