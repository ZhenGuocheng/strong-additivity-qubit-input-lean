import StrongAdditivity.MeanIntegrals
import StrongAdditivity.NegativeCofactor
import StrongAdditivity.SkewInversion

/-! # Positivity of the coefficient −(log A)ᵢₖ -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

namespace Axes
variable (e : Axes A)

theorem kappa_pos (h : A.PosDef) (ha : NegativeOff A) {i j : Fin 3} (hij : i ≠ j) :
    0 < e.kappa i j := by
  have hi := e.log_integral i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, sub_zero,
    Matrix.neg_apply] at hi
  rw [kappa, ← hi.2]
  refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ hi.1).2 ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (e.R_pos h ha hij (le_of_lt ht)).le
  · have hs : Ioi (0:ℝ) ⊆ Function.support (fun t => e.R t i j) := by
      intro t ht
      exact (e.R_pos h ha hij (le_of_lt ht)).ne'
    rw [inter_eq_self_of_subset_right hs]
    exact isOpen_Ioi.measure_pos volume nonempty_Ioi

end Axes

end Six

end StrongAdditivity
