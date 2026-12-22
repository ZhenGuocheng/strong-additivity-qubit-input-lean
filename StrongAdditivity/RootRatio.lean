import StrongAdditivity.LogRootBound
import StrongAdditivity.FrequencyScalar

/-! # Two scalar comparisons between a relative root gap and a truncated log gap -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Real Frequency
variable {x y : ℝ}

def rootRatio (x y : ℝ) := (√x-√y)/(√x+√y)

theorem rootRatio_gap (hx : 0 < x) (hy : 0 < y) :
    (rootRatio x y)^2 ≤ min 1 ((log x - log y)^2) := by
  have hn := sqrt_pos.mpr hx
  have hm := sqrt_pos.mpr hy
  have h := log_root_bound hn hm
  rw [sq_sqrt hx.le,sq_sqrt hy.le] at h
  have he : x-y = (√x-√y)*(√x+√y) := by
    rw [mul_comm,← sq_sub_sq,sq_sqrt hx.le,sq_sqrt hy.le]
  rw [he] at h
  rw [rootRatio,div_pow]
  refine le_min ((div_le_iff₀ (by positivity)).mpr ?_) ((div_le_iff₀ (by positivity)).mpr ?_)
  · nlinarith only [mul_nonneg hn.le hm.le]
  · nlinarith only [h,sq_nonneg ((√x+√y)*(log x - log y) - (√x-√y)),
      sq_nonneg (√x-√y)]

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
