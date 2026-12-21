import StrongAdditivity.KernelTail
import StrongAdditivity.PositiveIntegral

/-! # Uniform translation error for the integrable part of the kernel -/

noncomputable section
namespace StrongAdditivity
open Set MeasureTheory

def tailConstant (R : ℝ) := ∫ x in (-R)..R, kernelTail x

theorem endpoint_shift (a z : ℝ) :
    |∫ x in (z+a)..a, kernelTail x| ≤
      4 * Real.exp (-(|a|/2)) * Real.exp |z| := by
  have h : |∫ x in (z+a)..a, kernelTail x| ≤
      2*Real.exp ((|z|-|a|)/2) * |a - (z+a)| := by
    rw [← Real.norm_eq_abs]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    have hx' : |x-a| ≤ |z| := by
      rcases mem_uIoc.mp hx with h|h
      · rw [abs_of_nonpos (sub_nonpos.mpr h.2)]
        linarith [neg_le_abs z,h.1]
      · rw [abs_of_nonneg (sub_nonneg.mpr h.1.le)]
        linarith [le_abs_self z,h.2]
    rw [Real.norm_eq_abs,abs_of_pos (kernelTail_pos x)]
    apply (kernelTail_le x).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have hb : |a| ≤ |x-a| + |x| := by
      rw [abs_sub_comm]
      simpa only [sub_add_cancel] using abs_add_le (a-x) x
    linarith
  apply h.trans
  rw [show a-(z+a) = -z by ring,abs_neg,show (|z|-|a|)/2 = -(|a|/2)+|z|/2 by ring,
    Real.exp_add]
  have h₁ : |z| ≤ 2*Real.exp (|z|/2) := by linarith [Real.add_one_le_exp (|z|/2)]
  apply (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 *
    (Real.exp (-(|a|/2)) * Real.exp (|z|/2)))).trans_eq
  have he : Real.exp |z| = Real.exp (|z|/2)^2 := by rw [sq,← Real.exp_add,add_halves]
  rw [he]
  ring

theorem shift_tail {R : ℝ} (hr : 0 ≤ R) (z : ℝ) :
    |(∫ x in (z-R)..(z+R), kernelTail x) - tailConstant R| ≤
      8 * Real.exp (-(R/2)) * Real.exp |z| := by
  have hi (a b : ℝ) := continuous_kernelTail.intervalIntegrable a b (μ := volume)
  rw [tailConstant,intervalIntegral.integral_interval_sub_interval_comm (hi _ _) (hi _ _) (hi _ _)]
  apply (abs_sub _ _).trans
  have h₁ := endpoint_shift (-R) z
  have h₂ := endpoint_shift R z
  rw [abs_neg,abs_of_nonneg hr,← sub_eq_add_neg] at h₁
  rw [abs_of_nonneg hr] at h₂
  linarith

end StrongAdditivity
