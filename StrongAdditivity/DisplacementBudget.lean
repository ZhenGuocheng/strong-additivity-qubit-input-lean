import StrongAdditivity.TrialDisplacement

/-! # A dimension-free budget for the integrated finite difference -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F]

variable {r t : ℝ}

theorem displacement_budget (hr : 0 < r) (hr' : r ≤ 1) (ht : |t| ≤ window r)
    {m n e f : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 2) (hn : 0 ≤ n) (hn' : n ≤ (r^2)⁻¹)
    (he : 0 ≤ e) (he' : √e ≤ r^128) (hf : 0 ≤ f) :
    4 * f * √((1+Real.exp t)*m + (r^24)^2*n + (r^24)^2*e + 1) * √e / r^24 ≤
      12 * f * r^6 := by
  have hu : 1 ≤ (r^6)⁻¹ := (one_le_inv₀ (pow_pos hr _)).mpr (pow_le_one₀ hr.le hr')
  have hm₂ := mul_le_mul (window_budget hr hr' ht) hm' hm (by positivity)
  have hn₂ : (r^24)^2 * n ≤ 1 := by
    rw [← pow_mul]
    apply (mul_le_mul (pow_le_pow_of_le_one hr.le hr' (by decide : 2 ≤ 24*2)) hn' hn
      (by positivity)).trans_eq
    exact mul_inv_cancel₀ (pow_pos hr 2).ne'
  have he₂ : (r^24)^2 * e ≤ 1 := by
    apply (mul_le_of_le_one_left he (pow_le_one₀ (pow_nonneg hr.le _) (pow_le_one₀ hr.le hr'))).trans
    exact (Real.sqrt_le_iff.mp (he'.trans (pow_le_one₀ hr.le hr'))).2.trans_eq (one_pow _)
  have hs : √((1+Real.exp t)*m + (r^24)^2*n + (r^24)^2*e + 1) ≤ 3*(r^3)⁻¹ := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [mul_pow,inv_pow,← pow_mul r 3 2]
    norm_num
    linarith
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4*f)) he'
    (Real.sqrt_nonneg e) (by positivity)).trans
  calc
    _ = 12 * f * r^125 := by field_simp; ring
    _ ≤ 12 * f * r^30 := mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hr.le hr' (by decide : 30 ≤ 125)) (by positivity)
    _ = _ := by ring

end StrongAdditivity
