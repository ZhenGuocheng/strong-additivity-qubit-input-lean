import StrongAdditivity.LogisticFactors
import StrongAdditivity.ShiftKernel
import StrongAdditivity.UnitAverage

/-! # The convolution formulas for ψ and the translated kernel k -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Real

def psi (x : ℝ) := exp (-x/2) * shiftKernel x

theorem psi_zero : psi 0 = 1 := by simp [psi]

theorem psi_sinh {x : ℝ} (hx : x ≠ 0) : psi x = x / (2*sinh (x/2)) := by
  have he : exp x - 1 ≠ 0 := sub_ne_zero.mpr (by simpa using hx)
  have he' : exp (x/2) - exp (-(x/2)) ≠ 0 :=
    sub_ne_zero.mpr (fun h => hx (by linarith [exp_injective h]))
  rw [psi,shiftKernel,exp_slope x hx,sinh_eq,neg_div]
  field_simp
  simp only [mul_sub,← exp_add,show -(x/2)+x+x/2=x by ring,
    show -(x/2)+x+-(x/2)=0 by ring,exp_zero]
theorem shift_field (x y : ℝ) :
    sigmoid (x+y) * (1-sigmoid y) =
      logistic y * (exp x * logKernel 1 (exp x) (sigmoid y)) := by
  unfold logistic logKernel logLine
  rw [sigmoid_fraction (x+y),exp_add,sigmoid_fraction y]
  have h : 1 + exp y / (1 + exp y) * (exp x - 1) =
      (1+exp x*exp y)/(1+exp y) := by field_simp; ring
  rw [h]
  field_simp
  ring

theorem shift_convolution (x : ℝ) :
    Integrable (fun y => sigmoid (x+y) * (1-sigmoid y)) ∧
      (∫ y : ℝ, sigmoid (x+y) * (1-sigmoid y)) = shiftKernel x := by
  have ha := (Averages.kernel zero_lt_one (exp_pos x)).const_mul (exp x)
  have hb := log_slope_kernel (exp_pos x) zero_lt_one
  rw [Real.log_one,sub_zero,Real.log_exp] at hb
  have hi := ha.integrable
  have hh := ha.value
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,
    integrableOn_Ioc_iff_integrableOn_Ioo,sigmoid_integrability] at hi
  rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo,
    sigmoid_substitution,hb] at hh
  simp only [smul_eq_mul,← shift_field] at hi hh
  exact ⟨hi,hh⟩

theorem bell_field (x y : ℝ) :
    bell (x+y) * bell y = exp (-x/2) * (sigmoid (x+y) * (1-sigmoid y)) := by
  rw [bell,bell,sigmoid_complement,sigmoid_fraction]
  field_simp
  simp only [← exp_add]
  congr 1
  ring

theorem psi_convolution (x : ℝ) : (∫ y : ℝ, bell y * bell (x-y)) = psi x := by
  rw [← integral_neg_eq_self]
  simp only [bell_even,sub_neg_eq_add]
  have h (y : ℝ) : bell y * bell (x+y) = exp (-x/2) * (sigmoid (x+y) * (1-sigmoid y)) :=
    (mul_comm _ _).trans (bell_field x y)
  simp only [h,integral_const_mul,(shift_convolution x).2,psi]

end StrongAdditivity.IntegralProbe.Harmonic
