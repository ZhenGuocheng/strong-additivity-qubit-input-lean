import StrongAdditivity.FourierDecay

/-! # The two ratio moments controlling a translated exponential kernel -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Real
variable {x y v z : ℝ}

theorem ratio_moment (hx : 0 < x) (hy : 0 < y) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (he : x*z = y*v) :
    exp (|log x - log y|/2) * (y*v) ≤ x*v + y*z := by
  have hb := exp_le_exp.mpr (show |log x - log y|/2 ≤ |log x - log y| by
    linarith [abs_nonneg (log x-log y)])
  apply (mul_le_mul_of_nonneg_right hb (mul_nonneg hy.le hv)).trans
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hy h)),exp_sub,exp_log hx,exp_log hy,
      ← mul_assoc,div_mul_cancel₀ _ hy.ne']
    exact le_add_of_nonneg_right (mul_nonneg hy.le hz)
  rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log hx h)),neg_sub,exp_sub,exp_log hx,exp_log hy,
    ← he,← mul_assoc,div_mul_cancel₀ _ hx.ne']
  exact le_add_of_nonneg_left (mul_nonneg hx.le hv)

theorem decay_translate {f : ℝ → ℝ} (hf : ∀ s, |f s| ≤ 8 * exp (-|s|/4)) (c d : ℝ) :
    (f (c+d))^2 ≤ (8 * exp (-|c|/4))^2 * exp (|d|/2) := by
  rw [← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (hf _) 2).trans
  rw [mul_pow,mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sq,sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
  have he := abs_sub_abs_le_abs_sub c (-d)
  rw [abs_neg,sub_neg_eq_add] at he
  linarith only [he]

theorem decay_moment {f : ℝ → ℝ} (hf : ∀ s, |f s| ≤ 8 * exp (-|s|/4)) (c : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hv : 0 ≤ v) (hz : 0 ≤ z) (he : x*z = y*v) :
    f (c+(log x-log y))^2 * (y*v) ≤ (8 * exp (-|c|/4))^2 * (x*v+y*z) := by
  apply (mul_le_mul_of_nonneg_right (decay_translate hf c _) (mul_nonneg hy.le hv)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (ratio_moment hx hy hv hz he) (sq_nonneg _)

end StrongAdditivity.IntegralProbe.Harmonic
