import StrongAdditivity.ShiftKernel

/-! # The exponentially decaying correction to the positive part -/

noncomputable section
namespace StrongAdditivity

def kernelTail (z : ℝ) := (dslope Real.exp 0 |z|)⁻¹

theorem kernelTail_pos (z : ℝ) : 0 < kernelTail z :=
  inv_pos.mpr (exp_slope_pos _)

theorem continuous_kernelTail : Continuous kernelTail :=
  (continuous_exp_slope.comp continuous_abs).inv₀ fun z => (exp_slope_pos |z|).ne'

theorem shiftKernel_split (z : ℝ) : shiftKernel z = max z 0 + kernelTail z := by
  rcases lt_trichotomy z 0 with h|rfl|h
  · rw [shiftKernel,kernelTail,max_eq_right h.le,abs_of_neg h,exp_slope _ h.ne,
      exp_slope _ (neg_ne_zero.mpr h.ne),Real.exp_neg]
    have he := (Real.exp_lt_one_iff.mpr h).ne
    have ht := sub_ne_zero.mpr he
    have hh : (Real.exp z)⁻¹ - 1 ≠ 0 := by
      rw [← Real.exp_neg]
      exact sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr (neg_pos.mpr h)).ne'
    field_simp
    ring
  · simp [kernelTail,dslope_same,(Real.hasDerivAt_exp 0).deriv]
  · rw [shiftKernel,kernelTail,max_eq_left h.le,abs_of_pos h,exp_slope _ h.ne']
    have ht := sub_ne_zero.mpr (Real.one_lt_exp_iff.mpr h).ne'
    field_simp
    ring

theorem kernelTail_le (z : ℝ) : kernelTail z ≤ 2 * Real.exp (-(|z|/2)) := by
  by_cases h : z = 0
  · subst z
    norm_num [kernelTail,dslope_same,(Real.hasDerivAt_exp 0).deriv]
  have hp := abs_pos.mpr h
  have hn := sub_pos.mpr (Real.one_lt_exp_iff.mpr hp)
  rw [kernelTail,exp_slope _ hp.ne',inv_div,Real.exp_neg,← div_eq_mul_inv,
    div_le_div_iff₀ hn (Real.exp_pos _)]
  have he : Real.exp |z| = Real.exp (|z|/2)^2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [he]
  have h₁ := Real.add_one_le_exp (|z|/2)
  nlinarith [mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (|z|/2)).le]

theorem sq_le_exp_half (x : ℝ) : x^2 ≤ 8 * Real.exp (|x|/2) := by
  have h := Real.pow_div_factorial_le_exp (|x| / 2) (by positivity : 0 ≤ |x| / 2) 2
  norm_num at h
  nlinarith [sq_abs x]

end StrongAdditivity
