import StrongAdditivity.LogRootBound
import StrongAdditivity.FrequencyScalar

/-! # Two scalar comparisons between a relative root gap and a truncated log gap -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Real Frequency
variable {x y : ℝ}

def rootRatio (x y : ℝ) := (√x-√y)/(√x+√y)

theorem rootRatio_tanh {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    rootRatio x y = tanh (log (x/y) / 4) := by
  let r := log (x/y) / 4
  have ht : exp r * exp r = √x / √y := by
    rw [← exp_add,show r+r = log √x - log √y by
      rw [log_sqrt hx.le,log_sqrt hy.le]
      unfold r
      rw [log_div hx.ne' hy.ne']
      ring,exp_sub,exp_log (sqrt_pos.mpr hx),exp_log (sqrt_pos.mpr hy)]
  rw [Real.tanh_eq]
  change rootRatio x y = (exp r - exp (-r)) / (exp r + exp (-r))
  rw [← mul_div_mul_right _ _ (exp_pos r).ne',sub_mul,add_mul,← exp_add (-r),neg_add_cancel,
    exp_zero,ht,rootRatio]
  field_simp

theorem tanh_control {s : ℝ} (hs : 0 ≤ s) : (tanh s)^2 ≤ (2*s)^2 := by
  have he : tanh s = (1-exp (-s-s))/(1+exp (-s-s)) := by
    rw [Real.tanh_eq,← div_div_div_cancel_right₀ (show exp s ≠ 0 from (exp_pos _).ne'),
      sub_div,add_div,div_self (exp_pos s).ne',← exp_sub]
  have hp := exp_pos (-s-s)
  have hh := exp_le_one_iff.mpr (show -s-s ≤ 0 by linarith)
  rw [he]
  apply pow_le_pow_left₀ (div_nonneg (sub_nonneg.mpr hh) (by positivity))
  refine (div_le_self (sub_nonneg.mpr hh) (by linarith : 1 ≤ 1+exp (-s-s))).trans ?_
  linarith only [Real.add_one_le_exp (-s-s)]

theorem rootRatio_gap (hx : 0 < x) (hy : 0 < y) :
    (rootRatio x y)^2 ≤ min 1 ((log x - log y)^2) := by
  rw [rootRatio_tanh hx hy,log_div hx.ne' hy.ne']
  refine le_min (Real.tanh_sq_lt_one _).le ?_
  let t := (log x - log y)/4
  have hh : (tanh t)^2 ≤ (2*t)^2 := by
    rcases le_total 0 t with h|h
    · exact tanh_control h
    · simpa only [tanh_neg,neg_sq,mul_neg] using tanh_control (neg_nonneg.mpr h)
  exact hh.trans (by unfold t; nlinarith only [sq_nonneg (log x - log y)])

theorem weighted_gap_right (hx : 0 < x) (hy : 0 < y) :
    min 1 ((log x-log y)^2) * y ≤ 16 * (√x-√y)^2 := by
  have hn := sqrt_pos.mpr hx
  have hm := sqrt_pos.mpr hy
  by_cases h : √y ≤ 2*√x
  · have hh := log_weight hn hm h
    rw [log_sqrt hx.le,log_sqrt hy.le,← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hh
    have hs := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow,div_pow,sq_abs,sq_sqrt hy.le,mul_pow,sq_abs] at hs
    apply (mul_le_mul_of_nonneg_right (min_le_right 1 _) hy.le).trans
    linarith only [hs]
  · apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hy.le).trans
    have hh : √y ≤ 2*(√y-√x) := by linarith
    have ht := pow_le_pow_left₀ hm.le hh 2
    rw [sq_sqrt hy.le] at ht
    nlinarith only [ht,sq_nonneg (√x-√y)]

theorem weighted_gap_left (hx : 0 < x) (hy : 0 < y) :
    min 1 ((log x-log y)^2) * x ≤ 16 * (√x-√y)^2 := by
  rw [← neg_sub (log y),neg_sq,← neg_sub (√y),neg_sq]
  exact weighted_gap_right hy hx

end StrongAdditivity
