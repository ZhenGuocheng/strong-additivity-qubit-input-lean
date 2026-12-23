import StrongAdditivity.RealResolvent
import StrongAdditivity.SkewOrbit

/-! # Strict off-diagonal positivity of the inverse by cofactors -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

theorem cofactor_formula (A : RMat) (i j k : Fin 3)
    (h : i ≠ j) (hi : i ≠ k) (hj : j ≠ k) :
    adjugate A i j = A i k * A k j - A i j * A k k := by
  rw [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring

theorem cofactor_pos (h : A.PosDef) (ha : NegativeOff A) {i j : Fin 3} (hij : i ≠ j) :
    0 < adjugate A i j := by
  have hs : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide
  obtain ⟨k,hi,hj⟩ := hs i j hij
  rw [cofactor_formula A i j k hij hi hj]
  exact sub_pos.mpr ((mul_neg_of_neg_of_pos (ha i j hij) h.diag_pos).trans
    (mul_pos_of_neg_of_neg (ha i k hi) (ha k j hj.symm)))

namespace Axes
variable (e : Axes A)
include e

theorem R_pos (h : A.PosDef) (ha : NegativeOff A) {i j : Fin 3} (hij : i ≠ j)
    {t : ℝ} (ht : 0 ≤ t) : 0 < e.R t i j := by
  have hp := h.add_posSemidef (Matrix.PosSemidef.one.smul ht)
  have hn : NegativeOff (A+t • (1 : RMat)) := by
    intro a b hab
    simpa [hab] using ha a b hab
  have hc := cofactor_pos hp hn hij
  rw [← e.R_cofactor ht,Matrix.smul_apply,smul_eq_mul] at hc
  exact pos_of_mul_pos_right hc hp.det_pos.le

end Axes

end Six

end StrongAdditivity
