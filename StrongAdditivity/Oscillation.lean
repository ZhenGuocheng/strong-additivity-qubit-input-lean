import StrongAdditivity.FrequencyScalar
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! # The exact frequency integral on the unit interval about zero -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Real Frequency Set MeasureTheory
variable {v t : ℝ}

def oscillation (v t : ℝ) := ‖wave t v - 1‖^2

theorem oscillation_cos (v t : ℝ) : oscillation v t = 2 - 2 * cos (t*v) := by
  rw [oscillation,wave,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,sq_abs,
    mul_pow,sin_sq_eq_half_sub]
  ring_nf

theorem oscillation_cont (v : ℝ) : Continuous (oscillation v) := by
  simp_rw [show oscillation v = fun t => 2 - 2*cos (t*v) from funext (oscillation_cos v)]
  fun_prop

theorem integral_oscillation (v : ℝ) :
    (∫ t in (-1:ℝ)..1, oscillation v t) = 4 * (1 - sinc v) := by
  by_cases hv : v = 0
  · simp [hv,oscillation,wave]
  have h : IntervalIntegrable (fun t => (2:ℝ) * cos (t*v)) volume (-1) 1 :=
    (show Continuous (fun t => 2 * cos (t*v)) by fun_prop).intervalIntegrable _ _
  have he := intervalIntegral.mul_integral_comp_mul_right
    (f := cos) (a := -1) (b := 1) v
  rw [integral_cos,neg_one_mul,one_mul,sin_neg] at he
  simp_rw [oscillation_cos]
  rw [intervalIntegral.integral_sub intervalIntegrable_const h,
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul,
    sinc_of_ne_zero hv]
  field_simp
  linarith

end StrongAdditivity
