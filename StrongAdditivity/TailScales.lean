import StrongAdditivity.ScaleExponential
import StrongAdditivity.PenaltyDensity

/-! # Comparing both exponential remainders with every power of the repair scale -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {p c : ℝ}

theorem exp_vs_power (hc : 0 < c) (m : ℕ) (hm : 0 < m) (k : ℕ) {R : ℝ} (hr : 0 < R) :
    Real.exp (-c * R ^ (1/(m:ℝ))) ≤
      (((m*k).factorial:ℝ) / c ^ (m*k)) * R⁻¹ ^ k := by
  have hp := Real.pow_div_factorial_le_exp (c * R ^ (1/(m:ℝ))) (by positivity) (m*k)
  rw [neg_mul,Real.exp_neg]
  have he : (R ^ (1/(m:ℝ))) ^ (m*k) = R^k := by
    rw [← Real.rpow_mul_natCast hr.le,Nat.cast_mul,← mul_assoc,
      one_div,inv_mul_cancel₀ (by positivity : (m:ℝ) ≠ 0),one_mul,Real.rpow_natCast]
  refine (inv_anti₀ (by positivity) hp).trans_eq ?_
  rw [mul_pow,he,inv_div,inv_pow]
  field_simp

theorem small_power (hp : 0 < p) (hp' : p < 1) (hc : 0 < c) (m : ℕ) (hm : 0 < m)
    (L : ℝ) (hL : 0 ≤ L) (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, L * Real.exp (-c * ((p^n)⁻¹) ^ (1/(m:ℝ))) ≤ (p^n)^j := by
  let b := (((m*(j+1)).factorial:ℝ) / c ^ (m*(j+1)))
  have hi := (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp').const_mul (L * b)
  rw [mul_zero] at hi
  filter_upwards [hi.eventually (gt_mem_nhds zero_lt_one)] with n hn
  refine (mul_le_mul_of_nonneg_left
    (exp_vs_power hc m hm (j+1) (inv_pos.mpr (pow_pos hp n))) hL).trans ?_
  rw [inv_inv,pow_succ',← mul_assoc,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (le_of_lt hn)

end StrongAdditivity.IntegralProbe
