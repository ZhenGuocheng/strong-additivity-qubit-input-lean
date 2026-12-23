import StrongAdditivity.LogIntegral

/-! # The integral representation of the logarithmic mean -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

open Real
variable {a b : ℝ}

/-- The inverse logarithmic divided difference on the entire positive quadrant. -/
def meanLog (a b : ℝ) := (dslope Real.log a b)⁻¹

def bridge (a b t : ℝ) := exp (log a * t + log b * (1-t))

theorem bridge_powers (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    bridge a b t = a ^ t * b ^ (1-t) := by
  rw [bridge,Real.rpow_def_of_pos ha,Real.rpow_def_of_pos hb,exp_add]

theorem bridge_continuous (a b : ℝ) : Continuous (bridge a b) := by
  unfold bridge
  fun_prop

theorem bridge_deriv (a b t : ℝ) :
    HasDerivAt (bridge a b) (bridge a b t * (log a - log b)) t := by
  have ht := hasDerivAt_id' t
  simpa only [mul_one,mul_neg,sub_eq_add_neg,bridge] using!
    ((ht.const_mul (log a)).add ((ht.const_sub 1).const_mul (log b))).exp

theorem mean_integral (ha : 0 < a) (hb : 0 < b) :
    (∫ t in (0:ℝ)..1, bridge a b t) = meanLog a b := by
  by_cases he : b = a
  · subst b
    have h (t : ℝ) : bridge a a t = a := by
      rw [bridge,show log a*t + log a*(1-t) = log a by ring,Real.exp_log ha]
    simp [h,meanLog,dslope_same,(Real.hasDerivAt_log ha.ne').deriv]
  have hc : log a - log b ≠ 0 := sub_ne_zero.mpr fun h =>
    he ((Real.log_injOn_pos ha hb h).symm)
  have hi : IntervalIntegrable (bridge a b) volume 0 1 :=
    (bridge_continuous a b).intervalIntegrable _ _
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := bridge a b) (f' := fun t => bridge a b t * (log a - log b))
    (fun t _ => bridge_deriv a b t) (hi.mul_const _)
  rw [intervalIntegral.integral_mul_const] at hf
  simp only [bridge,mul_one,sub_self,mul_zero,add_zero,Real.exp_log ha,sub_zero,zero_add,
    Real.exp_log hb] at hf
  rw [meanLog,dslope_of_ne _ he,slope_def_field,inv_div,← neg_div_neg_eq,neg_sub,neg_sub]
  exact (eq_div_iff hc).mpr hf

end Six

end StrongAdditivity
