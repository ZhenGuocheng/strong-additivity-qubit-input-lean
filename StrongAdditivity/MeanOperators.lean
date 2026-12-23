import StrongAdditivity.RealPairing
import StrongAdditivity.MeanComparison

/-! # The logarithm differential and its inverse on real matrices -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

namespace Axes
variable (e : Axes A)

/-- The spectral multiplier for the derivative of the logarithm. -/
def L (e : Axes A) (H : RMat) : RMat :=
  outside e.U (Matrix.of fun i j => dslope Real.log (e.d j) (e.d i) * inside e.U H i j)

/-- Its inverse, acting by the logarithmic mean. -/
def omega (e : Axes A) (H : RMat) : RMat :=
  outside e.U (Matrix.of fun i j => meanLog (e.d j) (e.d i) * inside e.U H i j)

theorem L_entry (H : RMat) (i j) :
    inside e.U (e.L H) i j = dslope Real.log (e.d j) (e.d i) * inside e.U H i j := by
  rw [L,inside_outside,Matrix.of_apply]

theorem omega_entry (H : RMat) (i j) :
    inside e.U (e.omega H) i j = meanLog (e.d j) (e.d i) * inside e.U H i j := by
  rw [omega,inside_outside,Matrix.of_apply]

theorem slope (i j) :
    dslope Real.log (e.d j) (e.d i) = (meanLog (e.d j) (e.d i))⁻¹ := by
  rw [meanLog,inv_inv]

theorem slope_pos (i j) : 0 < dslope Real.log (e.d j) (e.d i) := by
  rw [e.slope]
  exact inv_pos.mpr (mean_pos (e.pos j) (e.pos i))

theorem omega_L (H : RMat) : e.omega (e.L H) = H := by
  apply inside_inj e.U
  ext i j
  rw [e.omega_entry,e.L_entry,e.slope,mul_inv_cancel_left₀ (mean_pos (e.pos j) (e.pos i)).ne']

theorem L_omega (H : RMat) : e.L (e.omega H) = H := by
  apply inside_inj e.U
  ext i j
  rw [e.L_entry,e.omega_entry,e.slope,inv_mul_cancel_left₀ (mean_pos (e.pos j) (e.pos i)).ne']

theorem omega_transpose (H : RMat) : (e.omega H)ᵀ = e.omega Hᵀ := by
  apply inside_inj e.U
  ext i j
  rw [inside_transpose,Matrix.transpose_apply,e.omega_entry,e.omega_entry,inside_transpose,
    Matrix.transpose_apply,mean_swap]

theorem L_transpose (H : RMat) : (e.L H)ᵀ = e.L Hᵀ := by
  apply inside_inj e.U
  ext i j
  rw [inside_transpose,Matrix.transpose_apply,e.L_entry,e.L_entry,inside_transpose,
    Matrix.transpose_apply,e.slope,e.slope,mean_swap]

theorem L_neg (H : RMat) : e.L (-H) = -e.L H := by
  apply inside_inj e.U
  ext i j
  rw [inside_neg,Matrix.neg_apply,e.L_entry,e.L_entry,inside_neg,Matrix.neg_apply,mul_neg]

theorem omega_neg (H : RMat) : e.omega (-H) = -e.omega H := by
  apply inside_inj e.U
  ext i j
  rw [inside_neg,Matrix.neg_apply,e.omega_entry,e.omega_entry,inside_neg,Matrix.neg_apply,mul_neg]

end Axes

end Six

end StrongAdditivity
