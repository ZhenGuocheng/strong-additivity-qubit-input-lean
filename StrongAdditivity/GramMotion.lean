import StrongAdditivity.PlaneDerivatives
import StrongAdditivity.PlaneMass

/-! # The first two derivatives of the real Gram path -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

open scoped Matrix.Norms.L2Operator

def first (p r : Slot → ℝ) : RMat :=
  ∑ i, planeBlock i (r (low i)) (r (high i))
    (crossV (xRoot p i) (yRoot p i) (r (low i)) (r (high i)))

def second (p r : Slot → ℝ) : RMat :=
  ∑ i, planeBlock i 0 0 (crossE (xRoot p i) (yRoot p i) (r (low i)) (r (high i)))

theorem first_symm (p r : Slot → ℝ) : (first p r)ᵀ = first p r := by
  simp only [first,Fin.sum_univ_three,Matrix.transpose_add,planeBlock_symm]

theorem second_trace (p r : Slot → ℝ) : (second p r).trace = 0 := by
  have he (X : RMat) : pair 1 X = X.trace := by simp [pair]
  rw [← he,second]
  have hn : ∀ i : Fin 3, i ≠ i+1 := by decide
  simp only [Fin.sum_univ_three,pair_add,pair_block,Matrix.one_apply_ne (hn _),
    Matrix.one_apply_ne (hn _).symm,mul_zero,zero_mul,add_zero]

theorem toC_sum (X : Fin 3 → RMat) : toC (∑ i, X i) = ∑ i, toC (X i) := by
  simp only [Fin.sum_univ_three,toC_add]

def Moving (f : ℝ → Slot → ℝ) (r : Slot → ℝ) (t : ℝ) :=
  ∀ i, HasDerivAt (fun s => f s i) (r i) t ∧ 0 < f t i

variable {f : ℝ → Slot → ℝ} {r : Slot → ℝ} {t : ℝ}

theorem Moving.pos (h : Moving f r t) : ∀ i, 0 < f t i := fun i => (h i).2

theorem Moving.gram_first (h : Moving f r t) (ε : ℝ) :
    HasDerivAt (fun s => toC (gram (xRoot (f s)) (yRoot (f s)) ε)) (toC (first (f t) r)) t := by
  simp only [gram,first,toC_add,toC_sum]
  apply HasDerivAt.add_const
  apply HasDerivAt.fun_sum
  intro i _
  exact deriv_atom i (h (low i)).1 (h (high i)).1 (h (low i)).2 (h (high i)).2

theorem Moving.gram_second (h : Moving f r t) :
    HasDerivAt (fun s => toC (first (f s) r)) (toC (second (f t) r)) t := by
  simp only [first,second,toC_sum]
  apply HasDerivAt.fun_sum
  intro i _
  exact deriv_block_speed i (h (low i)).1 (h (high i)).1 (h (low i)).2 (h (high i)).2

end Six

end StrongAdditivity
