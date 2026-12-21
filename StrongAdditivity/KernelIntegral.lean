import StrongAdditivity.TailIntegral

/-! # Recovering a quadratic moment from translated two-copy kernels -/

noncomputable section
namespace StrongAdditivity
open MeasureTheory Set

theorem posPart_exp_error {R : ℝ} (hr : 0 ≤ R) (z : ℝ) :
    |(∫ x in (z-R)..(z+R), max x 0) - (z+R)^2/2| ≤
      4 * Real.exp (-(R/2)) * Real.exp |z| := by
  rcases le_total |z| R with h|h
  · rw [posPart_exact h,sub_self,abs_zero]
    positivity
  apply (posPart_error hr z).trans
  rw [mul_assoc,← Real.exp_add]
  linarith [sq_le_exp_half z,
    Real.exp_le_exp.mpr (by linarith : |z|/2 ≤ -(R/2)+|z|)]

def kernelOffset (R : ℝ) := R^2/2 + tailConstant R

theorem kernel_integral {R : ℝ} (hr : 0 ≤ R) (z : ℝ) :
    |(∫ t in (-R)..R, shiftKernel (z-t)) - (z^2/2 + R*z + kernelOffset R)| ≤
      12 * Real.exp (-(R/2)) * Real.exp |z| := by
  have he : (∫ t in (-R)..R, shiftKernel (z-t)) =
      (∫ x in (z-R)..(z+R), max x 0) + ∫ x in (z-R)..(z+R), kernelTail x := by
    rw [intervalIntegral.integral_comp_sub_left,sub_neg_eq_add]
    simp_rw [shiftKernel_split]
    exact intervalIntegral.integral_add ((continuous_id.max continuous_const).intervalIntegrable _ _)
      (continuous_kernelTail.intervalIntegrable _ _)
  rw [he,abs_le,kernelOffset]
  have ha := abs_le.mp (posPart_exp_error hr z)
  have hb := abs_le.mp (shift_tail hr z)
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]

end StrongAdditivity
