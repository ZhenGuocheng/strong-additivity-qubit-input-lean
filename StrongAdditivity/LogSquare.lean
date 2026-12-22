import StrongAdditivity.LogRootBound

/-! # Second logarithmic moment with inverse weights -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Real

theorem weighted_log_sq_side {x y v z : ℝ} (hy : 0 < y) (h : y ≤ x)
    (hv : 0 ≤ v) (hz : y * z = x * v) :
    |(x - y) * v| * (log x - log y)^2 ≤ x * z := by
  have hx := hy.trans_le h
  have ht := (log_gap_sqrt hy hx h).trans (sub_le_self x hy.le)
  have hs := pow_le_pow_left₀
    (mul_nonneg (sub_nonneg.mpr (log_le_log hy h)) (by positivity)) ht 2
  rw [mul_pow,mul_pow,sq_sqrt hy.le,sq_sqrt hx.le] at hs
  have hl : y * (log x - log y)^2 ≤ x := by
    apply le_of_mul_le_mul_right _ hx
    rw [← sq,mul_comm y,mul_assoc]
    exact hs
  rw [abs_of_nonneg (mul_nonneg (sub_nonneg.mpr h) hv)]
  calc
    _ ≤ (x * v) * (log x - log y)^2 := by gcongr; exact sub_le_self _ hy.le
    _ = y * (log x - log y)^2 * z := by rw [← hz]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hl
      (nonneg_of_mul_nonneg_right (hz.symm ▸ mul_nonneg hx.le hv) hy)

theorem weighted_log_sq {x y v u z : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hv : 0 ≤ v) (hu : 0 ≤ u) (hz : 0 ≤ z)
    (h₁ : x * u = y * v) (h₂ : y * z = x * v) :
    |(x - y) * v| * (log x - log y)^2 ≤ y * u + x * z := by
  rcases le_total y x with h|h
  · exact (weighted_log_sq_side hy h hv h₂).trans (le_add_of_nonneg_left (by positivity))
  · rw [← neg_sub y x,neg_mul,abs_neg,← neg_sub (log y) (log x),neg_sq]
    exact (weighted_log_sq_side hx h hv h₁).trans (le_add_of_nonneg_right (by positivity))

end StrongAdditivity
