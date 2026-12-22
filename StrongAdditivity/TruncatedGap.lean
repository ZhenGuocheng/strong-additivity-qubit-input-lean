import StrongAdditivity.Oscillation
import Mathlib.Analysis.Real.Pi.Bounds

/-! # An explicit lower bound for the integrated squared wave difference -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Real Frequency Set MeasureTheory
variable {v t : ℝ}

theorem oscillation_small (hv : |v| ≤ 2) (ht : |t| ≤ 1) :
    (v^2 / 4) * t^2 ≤ oscillation v t := by
  have hx : |t*v| ≤ π := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg v) ht).trans (hv.trans two_le_pi)
  have hπ : (1:ℝ)/8 ≤ 2/π^2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ pi_pos.le pi_lt_four.le 2]
  have hh := mul_le_mul_of_nonneg_right hπ (sq_nonneg (t*v))
  rw [oscillation_cos]
  linarith only [hh,cos_le_one_sub_mul_cos_sq hx]

theorem small_integral (hv : |v| ≤ 2) :
    v^2 / 6 ≤ ∫ t in (-1:ℝ)..1, oscillation v t := by
  have hh := intervalIntegral.integral_mono_on (μ := volume)
    (show (-1:ℝ) ≤ 1 by norm_num)
    ((show Continuous (fun t : ℝ => (v^2/4)*t^2) by fun_prop).intervalIntegrable _ _)
    ((oscillation_cont v).intervalIntegrable _ _)
    (fun _ ht => oscillation_small hv (abs_le.mpr ht))
  rw [intervalIntegral.integral_const_mul,integral_pow] at hh
  norm_num at hh
  linarith

theorem large_integral (hv : 2 ≤ |v|) :
    2 ≤ ∫ t in (-1:ℝ)..1, oscillation v t := by
  have hp : 0 < |v| := by linarith
  have hh : sin v / v ≤ 1/2 := by
    apply (le_abs_self _).trans
    rw [abs_div,div_le_iff₀ hp]
    linarith only [abs_sin_le_one v,hv]
  rw [integral_oscillation,sinc_of_ne_zero (abs_pos.mp hp)]
  linarith

theorem truncated_gap (v : ℝ) :
    min 1 (v^2) ≤ 6 * ∫ t in (-1:ℝ)..1, oscillation v t := by
  rcases le_total |v| 2 with hv|hv
  · apply (min_le_right _ _).trans
    linarith only [small_integral hv]
  · apply (min_le_left _ _).trans
    linarith only [large_integral hv]

end StrongAdditivity
