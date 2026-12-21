import StrongAdditivity.DecayRules
import StrongAdditivity.KernelTail

/-! # Exponential tails at the reciprocal comparison scale -/

noncomputable section
namespace StrongAdditivity.DecayScale
open Filter Topology

theorem half_exp_pow {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Real.exp (-(x⁻¹/2)) ≤ ((n.factorial : ℝ) * 2^n) * x^n := by
  have h := Real.pow_div_factorial_le_exp (x⁻¹/2) (by positivity) n
  rw [Real.exp_neg]
  refine (one_div _).symm.trans_le ((one_div_le_one_div_of_le (by positivity) h).trans_eq ?_)
  rw [one_div,inv_div,div_pow,inv_pow]
  field_simp

theorem exp_fast (s : DecayScale) :
    s.Fast fun j => Real.exp (-((s.x j)⁻¹/2)) := by
  intro n
  let b : ℝ := ((n+1).factorial : ℝ) * 2^(n+1)
  have hh := s.limit.const_mul b
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds zero_lt_one)] with j h
  rw [abs_of_pos (Real.exp_pos _)]
  refine (half_exp_pow (s.pos j) (n+1)).trans ?_
  change b * s.x j ^ (n+1) ≤ _
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg (s.pos j).le _) (le_of_lt h)

end StrongAdditivity.DecayScale
