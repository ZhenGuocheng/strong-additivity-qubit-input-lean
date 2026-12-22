import StrongAdditivity.LogisticFactors
import StrongAdditivity.ProbeMeasure

/-! # Exponential bounds on both factors and their convolutions -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Real

theorem exp_mass {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ => exp (-|x|/a)) ∧ (∫ x : ℝ, exp (-|x|/a)) = 2*a := by
  have he : (fun x : ℝ => exp (-|x|/a)) = fun x => laplace (a⁻¹*x) := by
    ext x
    rw [laplace,abs_mul,abs_of_pos (inv_pos.mpr ha)]
    congr 1
    ring
  rw [he,integrable_comp_mul_left_iff laplace (inv_ne_zero ha.ne'),
    Measure.integral_comp_mul_left,laplace_integrable.2,smul_eq_mul]
  exact ⟨laplace_integrable.1,by simp [abs_of_pos ha,mul_comm]⟩

theorem bell_le (x : ℝ) : bell x ≤ exp (-|x|/2) := by
  have he : bell x = bell |x| := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,bell_even]
  rw [he,bell]
  calc
    _ ≤ exp (|x|/2) / exp |x| :=
      div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) (le_add_of_nonneg_left zero_le_one)
    _ = _ := by rw [← exp_sub]; congr 1; ring

theorem logistic_exp (x : ℝ) : logistic x ≤ exp (-|x|/2) := by
  rw [← bell_sq,sq]
  exact (mul_le_of_le_one_right (bell_pos x).le
    ((bell_le x).trans (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg x])))).trans (bell_le x)

theorem convolution_decay {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (hc : Continuous f)
    (he : ∀ x, f x ≤ exp (-|x|/2)) (x : ℝ) :
    Integrable (fun y => f y * f (x-y)) ∧
    |∫ y, f y * f (x-y)| ≤ 8 * exp (-|x|/4) := by
  have hm (y : ℝ) : ‖f y * f (x-y)‖ ≤ exp (-|x|/4) * exp (-|y|/4) := by
    rw [Real.norm_of_nonneg (mul_nonneg (hf _) (hf _))]
    refine (mul_le_mul (he _) (he _) (hf _) (exp_pos _).le).trans ?_
    rw [← exp_add,← exp_add,Real.exp_le_exp]
    linarith [abs_nonneg (x-y),abs_sub_abs_le_abs_sub x y]
  obtain ⟨hi,hj⟩ := exp_mass (by norm_num : (0:ℝ) < 4)
  have hk := hi.const_mul (exp (-|x|/4))
  constructor
  · exact hk.mono' (hc.mul (hc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (Eventually.of_forall hm)
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hk (Eventually.of_forall hm)).trans_eq
  rw [integral_const_mul,hj]
  ring

end StrongAdditivity.IntegralProbe.Harmonic
