import StrongAdditivity.XLogX
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Logarithmic endpoint estimates for the determinant integral -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {x t : ℝ}

def ratioLog (x t : ℝ) : ℝ := Real.log ((t+x)/t)

theorem ratio_lower (hx : 0 ≤ x) (ht : 0 < t) :
    x/(t+x) ≤ ratioLog x t := by
  have h : 0 < t+x := by positivity
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos (div_pos h ht))
  rw [inv_div]
  exact le_of_eq (by field_simp; ring)

theorem ratio_upper (hx : 0 ≤ x) (ht : 0 < t) :
    ratioLog x t ≤ x/t := by
  apply (Real.log_le_sub_one_of_pos (div_pos (add_pos_of_pos_of_nonneg ht hx) ht)).trans
  exact le_of_eq (by field_simp; ring)

theorem shifted_ratio (x y : ℝ) :
    Tendsto (fun t : ℝ => (t+x)/(t+y)) atTop (𝓝 1) := by
  have ht : Tendsto (fun t : ℝ => t+y) atTop atTop := tendsto_atTop_add_const_right _ y tendsto_id
  have he := (ht.const_div_atTop (x-y)).const_add 1
  rw [add_zero] at he
  apply he.congr'
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with t h
  change 0 < t+y at h
  field_simp
  ring

theorem ratio_limit (hx : 0 ≤ x) :
    Tendsto (fun t => t * ratioLog x t) atTop (𝓝 x) := by
  have he := (shifted_ratio 0 x).mul_const x
  simp only [add_zero,one_mul] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' he tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    simpa only [div_mul_eq_mul_div,mul_div_assoc] using
      mul_le_mul_of_nonneg_left (ratio_lower hx ht) ht.le
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact (mul_le_mul_of_nonneg_left (ratio_upper hx ht) ht.le).trans_eq (mul_div_cancel₀ _ ht.ne')

end Six

end StrongAdditivity
