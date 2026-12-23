import StrongAdditivity.FrequencyScalar

/-! # Fourth logarithmic moment and the phase difference quotient -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

theorem fourth_le (x : ℝ) (hx : 0 ≤ x) : x^4 ≤ 256 * Real.exp x := by
  have hh : x ≤ 4 * Real.exp (x/4) := by linarith only [Real.add_one_le_exp (x/4)]
  have hp := pow_le_pow_left₀ hx hh 4
  rw [mul_pow,← Real.exp_nat_mul,show ((4:ℕ) : ℝ)*(x/4) = x by push_cast; ring] at hp
  rwa [show (4:ℝ)^4 = 256 by norm_num] at hp

theorem log_fourth {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.log y - Real.log x)^4 ≤ 256 * (x/y+y/x) := by
  rcases le_total x y with h|h
  · apply (fourth_le _ (sub_nonneg.mpr (Real.log_le_log hx h))).trans
    rw [Real.exp_sub,Real.exp_log hy,Real.exp_log hx]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by norm_num)
  rw [show (Real.log y-Real.log x)^4 = (Real.log x-Real.log y)^4 by ring]
  apply (fourth_le _ (sub_nonneg.mpr (Real.log_le_log hy h))).trans
  rw [Real.exp_sub,Real.exp_log hx,Real.exp_log hy]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by norm_num)

theorem wave_remainder (t x : ℝ) :
    ‖wave t x - 1 - Complex.I * ((t*x:ℝ):ℂ)‖ ≤ 2*(t*x)^2 := by
  by_cases h : |t*x| ≤ 1
  · have hn : ‖Complex.I * ((t*x:ℝ):ℂ)‖ ≤ 1 := by simpa using h
    have he := Complex.norm_exp_sub_one_sub_id_le hn
    rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
    exact he.trans (by nlinarith)
  unfold wave
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have hg : ‖Complex.exp (Complex.I * ((t*x:ℝ):ℂ)) - 1‖ ≤ |t*x| :=
    Real.norm_exp_I_mul_ofReal_sub_one_le
  nlinarith only [hg,sq_abs (t*x),not_le.mp h]

theorem scalar_remainder (t : ℝ) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ‖wave t (Real.log y-Real.log x)-1 -
        Complex.I * ((t*(Real.log y-Real.log x) : ℝ):ℂ)‖^2 ≤
      (1024*t^4) * (x/y+y/x) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (wave_remainder t _) 2).trans
  linarith only [mul_le_mul_of_nonneg_left (log_fourth hx hy) (pow_nonneg (sq_nonneg t) 2)]

end StrongAdditivity.Imaginary
