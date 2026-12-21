import StrongAdditivity.LogMean

/-! # Comparing an amplitude and a phase variation in each spectral pair -/

noncomputable section
namespace StrongAdditivity

theorem sqrt_young (x y : ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 / (√a * √b) * (4 * (x * y)) ≤ 2 * (x ^ 2 / a + y ^ 2 / b) := by
  have h : 4 * ((x / √a) * (y / √b)) ≤ 2 * ((x / √a) ^ 2 + (y / √b) ^ 2) := by
    nlinarith [sq_nonneg (x / √a - y / √b)]
  rw [div_pow, div_pow, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le, div_mul_div_comm] at h
  convert h using 1
  ring

theorem normSq_diff (z w : ℂ) :
    Complex.normSq (z + star w) - Complex.normSq (Complex.I * (z - star w)) =
      4 * (z * w).re := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

theorem spectral_young (z w : ℂ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    dslope Real.log a b * Complex.normSq (z + star w) -
        dslope Real.log a b * Complex.normSq (Complex.I * (z - star w)) ≤
      2 * (Complex.normSq z / a + Complex.normSq w / b) := by
  obtain ⟨hl, hu⟩ := log_diff_bounds ha hb
  rw [← mul_sub, normSq_diff, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  calc
    _ ≤ dslope Real.log a b * (4 * (‖z‖ * ‖w‖)) := by
      rw [← norm_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num)) hl
    _ ≤ 1 / (√a * √b) * (4 * (‖z‖ * ‖w‖)) :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ _ := sqrt_young _ _ ha hb

end StrongAdditivity
