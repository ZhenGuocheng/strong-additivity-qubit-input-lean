import StrongAdditivity.LogarithmicMean

/-! # The geometric lower bound and the logarithmic mean gap -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

open Real
variable {a b : ℝ}

theorem mean_swap (a b : ℝ) : meanLog a b = meanLog b a := by
  by_cases h : a = b
  · rw [h]
  rw [meanLog,meanLog,dslope_of_ne _ h,dslope_of_ne _ (Ne.symm h),slope_def_field,
    slope_def_field,← neg_sub (log a),← neg_sub a,neg_div_neg_eq]

theorem mean_same (ha : 0 < a) : meanLog a a = a := by
  rw [meanLog,dslope_same,(Real.hasDerivAt_log ha.ne').deriv,inv_inv]

theorem bridge_pair (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    2 * √(a*b) ≤ bridge a b t + bridge b a t := by
  have hp : bridge a b t * bridge b a t = a*b := by
    rw [bridge,bridge,← Real.exp_add,
      show log a*t + log b*(1-t) + (log b*t + log a*(1-t)) = log a+log b by ring,
      Real.exp_add,Real.exp_log ha,Real.exp_log hb]
  have hm : 0 < bridge a b t := Real.exp_pos _
  have hn : 0 < bridge b a t := Real.exp_pos _
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg (bridge a b t - bridge b a t)]

theorem mean_geometric (ha : 0 < a) (hb : 0 < b) : √(a*b) ≤ meanLog a b := by
  have h₁ := (bridge_continuous a b).intervalIntegrable (μ := volume) 0 1
  have h₂ := (bridge_continuous b a).intervalIntegrable (μ := volume) 0 1
  have he := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_const (c := 2 * √(a*b))) (h₁.add h₂)
    (fun t _ => bridge_pair ha hb t)
  rw [intervalIntegral.integral_const,sub_zero,one_smul,intervalIntegral.integral_add h₁ h₂,
    mean_integral ha hb,mean_integral hb ha,mean_swap b a] at he
  linarith

theorem mean_pos (ha : 0 < a) (hb : 0 < b) : 0 < meanLog a b :=
  (Real.sqrt_pos.mpr (mul_pos ha hb)).trans_le (mean_geometric ha hb)

theorem mean_gap (ha : 0 < a) (hb : 0 < b) :
    a+b-2*meanLog a b ≤ (a-b)^2 / (a+b+2*meanLog a b) := by
  have hp := mean_pos ha hb
  have he : a*b ≤ meanLog a b ^ 2 := (Real.sqrt_le_iff.mp (mean_geometric ha hb)).2
  rw [le_div_iff₀ (by positivity)]
  nlinarith

end Six

end StrongAdditivity
