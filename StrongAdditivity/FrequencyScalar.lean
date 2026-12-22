import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import StrongAdditivity.Frame

/-! # Uniform bounds on the imaginary powers of two scalars -/

noncomputable section
namespace StrongAdditivity.Frequency
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

def wave (t x : ℝ) := Complex.exp (Complex.I * ((t*x : ℝ) : ℂ))

@[simp] theorem wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]

@[simp] theorem norm_wave (t x : ℝ) : ‖wave t x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

@[simp] theorem star_wave (t x : ℝ) : star (wave t x) = wave (-t) x := by
  simp [wave,← Complex.exp_conj]

theorem wave_add (s t x : ℝ) : wave (s+t) x = wave s x * wave t x := by
  simp [wave,add_mul,mul_add,Complex.exp_add]

theorem wave_gap (t x y : ℝ) :
    ‖wave t x - wave t y‖ ≤ |t| * |x-y| := by
  have he : wave t x - wave t y = (wave t (x-y) - 1) * wave t y := by
    rw [sub_mul,one_mul,wave,wave,wave,← Complex.exp_add,← mul_add,← Complex.ofReal_add,
      ← mul_add,sub_add_cancel]
  rw [he,norm_mul,norm_wave,mul_one,← abs_mul,← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem log_weight {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : b ≤ 2*a) :
    |Real.log a - Real.log b| * b ≤ 2 * |a-b| := by
  rw [← abs_of_pos hb,← abs_mul,abs_of_pos hb]
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  have k := Real.log_le_sub_one_of_pos (div_pos hb ha)
  rw [Real.log_div ha.ne' hb.ne'] at h
  rw [Real.log_div hb.ne' ha.ne'] at k
  have hu := mul_le_mul_of_nonneg_right h hb.le
  have hv := mul_le_mul_of_nonneg_right k ha.le
  rw [sub_mul (a/b),div_mul_cancel₀ _ hb.ne',one_mul] at hu
  rw [sub_mul (b/a),div_mul_cancel₀ _ ha.ne',one_mul] at hv
  rcases le_total a b with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)]
    have hp := sub_nonneg.mpr (Real.log_le_log ha he)
    have ht := mul_le_mul_of_nonneg_left hc hp
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hb.le)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr he),abs_of_nonneg
      (mul_nonneg (sub_nonneg.mpr (Real.log_le_log hb he)) hb.le)]
    linarith

theorem weighted_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
    ‖wave t (Real.log x) - wave t (Real.log y)‖ * √y ≤
      (4*(1+|t|)) * |√x-√y| := by
  have hp := Real.sqrt_pos.mpr hx
  have hq := Real.sqrt_pos.mpr hy
  rcases le_total (√y) (2*√x) with h|h
  · have hh := log_weight hp hq h
    rw [Real.log_sqrt hx.le,Real.log_sqrt hy.le,← sub_div,abs_div,abs_of_pos
      (by norm_num : (0:ℝ) < 2)] at hh
    apply (mul_le_mul_of_nonneg_right (wave_gap t _ _) hq.le).trans
    nlinarith only [mul_le_mul_of_nonneg_left hh (abs_nonneg t),abs_nonneg (√x-√y)]
  · have hd := norm_sub_le (wave t (Real.log x)) (wave t (Real.log y))
    rw [norm_wave,norm_wave] at hd
    have he := mul_le_mul_of_nonneg_right hd hq.le
    rw [abs_of_nonpos (show √x-√y ≤ 0 by linarith)]
    nlinarith only [he,h,hp,mul_nonneg (abs_nonneg t) (show 0 ≤ √y-√x by linarith)]

end StrongAdditivity.Frequency
