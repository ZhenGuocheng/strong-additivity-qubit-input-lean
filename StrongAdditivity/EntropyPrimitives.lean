import StrongAdditivity.ShiftedRatio

/-! # Two one-signed parts of the integral for x log x -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {x t : ℝ}

def kernelA (x t : ℝ) := x/(t+1) - x/(t+x)
def kernelB (x t : ℝ) := x/(t+x) - ratioLog x t

def primitiveA (x t : ℝ) := x * (Real.log (t+1) - Real.log (t+x))
def primitiveB (x t : ℝ) := t * Real.log t - t * Real.log (t+x)

theorem primitiveA_limit (x : ℝ) :
    Tendsto (primitiveA x) atTop (𝓝 0) := by
  have he := ((shifted_ratio 1 x).log one_ne_zero).const_mul x
  rw [Real.log_one,mul_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop (-x)] with t ht hu
  rw [Real.log_div (by positivity) (by linarith : t+x ≠ 0)]
  rfl

theorem primitiveB_limit (hx : 0 ≤ x) :
    Tendsto (primitiveB x) atTop (𝓝 (-x)) := by
  apply (ratio_limit hx).neg.congr'
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [ratioLog,Real.log_div (by positivity) ht.ne',primitiveB]
  ring

theorem derivativeA (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (primitiveA x) (kernelA x t) t := by
  have h₁ := ((hasDerivAt_id' t).add_const 1).log (by positivity)
  have h₂ := ((hasDerivAt_id' t).add_const x).log (by positivity)
  convert (h₁.sub h₂).const_mul x using 1
  · rfl
  unfold kernelA
  ring

theorem derivativeB (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (primitiveB x) (kernelB x t) t := by
  have h := hasDerivAt_id' t
  have h₂ := (h.add_const x).log (by positivity)
  convert (h.mul (h.log ht.ne')).sub (h.mul h₂) using 1
  · rfl
  rw [kernelB,ratioLog,Real.log_div (by positivity) ht.ne']
  field_simp
  ring

end Six

end StrongAdditivity
