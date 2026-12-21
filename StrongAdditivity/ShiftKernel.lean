import StrongAdditivity.HessianScale

/-! # The translated kernel of the two-copy variation -/

noncomputable section
namespace StrongAdditivity

def shiftKernel (z : ℝ) := Real.exp z * (dslope Real.exp 0 z)⁻¹

theorem exp_slope (z : ℝ) (hz : z ≠ 0) :
    dslope Real.exp 0 z = (Real.exp z-1)/z := by
  rw [dslope_of_ne _ hz,slope_def_field,sub_zero,Real.exp_zero]

theorem exp_slope_pos (z : ℝ) : 0 < dslope Real.exp 0 z := by
  rcases lt_trichotomy z 0 with h|rfl|h
  · rw [exp_slope z h.ne]
    exact div_pos_of_neg_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr h)) h
  · rw [dslope_same,(Real.hasDerivAt_exp _).deriv,Real.exp_zero]
    norm_num
  · rw [exp_slope z h.ne']
    exact div_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr h)) h

@[simp] theorem shiftKernel_zero : shiftKernel 0 = 1 := by
  rw [shiftKernel,dslope_same,(Real.hasDerivAt_exp _).deriv,Real.exp_zero,inv_one,mul_one]

theorem continuous_exp_slope : Continuous (dslope Real.exp 0) :=
  continuousOn_univ.mp ((continuousOn_dslope Filter.univ_mem).mpr
    ⟨Real.continuous_exp.continuousOn,Real.differentiable_exp 0⟩)

theorem continuous_shiftKernel : Continuous shiftKernel :=
  Real.continuous_exp.mul (continuous_exp_slope.inv₀ (fun z => (exp_slope_pos z).ne'))

theorem shiftKernel_pos (z : ℝ) : 0 < shiftKernel z :=
  mul_pos (Real.exp_pos z) (inv_pos.mpr (exp_slope_pos z))

theorem log_slope_kernel {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * dslope Real.log y x = shiftKernel (Real.log x - Real.log y) := by
  by_cases h : x = y
  · subst y
    rw [sub_self,shiftKernel_zero,dslope_same,(Real.hasDerivAt_log hx.ne').deriv,
      mul_inv_cancel₀ hx.ne']
  have hz : Real.log x - Real.log y ≠ 0 :=
    sub_ne_zero.mpr (mt (Real.log_injOn_pos hx hy) h)
  rw [shiftKernel, exp_slope _ hz,Real.exp_sub,Real.exp_log hx,Real.exp_log hy,
    dslope_of_ne _ h,slope_def_field]
  have he : x/y - 1 ≠ 0 := sub_ne_zero.mpr (mt (div_eq_one_iff_eq hy.ne').mp h)
  field_simp

end StrongAdditivity
