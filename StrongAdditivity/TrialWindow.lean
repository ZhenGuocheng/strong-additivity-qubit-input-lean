import StrongAdditivity.KernelIntegral

/-! # Choosing the interval of relative scales and the perturbation size -/

noncomputable section
namespace StrongAdditivity
open MeasureTheory Set

def window (r : ℝ) := -(6 * Real.log r)

variable {r t : ℝ}

theorem window_nonneg (hr : 0 < r) (hr' : r ≤ 1) : 0 ≤ window r :=
  neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (Real.log_nonpos hr.le hr'))

theorem window_tail (hr : 0 < r) : Real.exp (-(window r/2)) = r^3 := by
  rw [window,show -(-(6*Real.log r)/2) = (3:ℕ) * Real.log r by push_cast; ring,
    Real.exp_nat_mul,Real.exp_log hr]

theorem window_range (hr : 0 < r) (ht : |t| ≤ window r) :
    r^6 ≤ Real.exp t ∧ Real.exp t ≤ (r^6)⁻¹ := by
  have ha : Real.exp (-window r) = r^6 := by
    rw [window,neg_neg,show (6:ℝ) = (6:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hr]
  have hb : Real.exp (window r) = (r^6)⁻¹ := by rw [← ha,Real.exp_neg,inv_inv]
  exact ⟨ha.symm.trans_le (Real.exp_le_exp.mpr (abs_le.mp ht).1),
    (Real.exp_le_exp.mpr (abs_le.mp ht).2).trans_eq hb⟩

theorem window_budget (hr : 0 < r) (hr' : r ≤ 1) (ht : |t| ≤ window r) :
    1 + Real.exp t ≤ 2 * (r^6)⁻¹ := by
  have hh := (window_range hr ht).2
  have he := one_le_inv₀ (pow_pos hr 6) |>.mpr (pow_le_one₀ hr.le hr')
  linarith

theorem shear_size (hr : 0 < r) (ht : |t| ≤ window r) {c : ℝ} (hc : c ≤ (r^2)⁻¹) :
    (r^24)^2 * c ≤ (r^20)^2 * Real.exp t := by
  apply (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (window_range hr ht).1 (sq_nonneg (r^20)))
  exact le_of_eq (by field_simp)

theorem shear_budget (hr : 0 < r) (hr' : r ≤ 1) (ht : |t| ≤ window r)
    {m : ℝ} (hm : 0 ≤ m) :
    56 * (r^20)^3 * (1+Real.exp t) * m / (r^24)^2 ≤ 112 * m * r^6 := by
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (window_budget hr hr' ht)
    (by positivity : 0 ≤ 56 * (r^20)^3)) hm).trans_eq
  field_simp
  ring

theorem score_budget (hr : 0 < r) (hr' : r ≤ 1) (ht : |t| ≤ window r)
    {g a : ℝ} (ha : 0 ≤ a) (hg : g ≤ a * r^63) :
    (1+Real.exp t) * g / (r^24)^2 ≤ 2 * a * r^9 := by
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 1+Real.exp t)).trans
  apply (mul_le_mul_of_nonneg_right (window_budget hr hr' ht) (by positivity :
    0 ≤ a*r^63)).trans_eq
  field_simp

end StrongAdditivity
