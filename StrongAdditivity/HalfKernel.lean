import StrongAdditivity.KernelConstant

/-! # Integrated kernel with half-exponential weights -/

noncomputable section
namespace StrongAdditivity

open Set MeasureTheory

theorem tail_dominated (x : ℝ) : kernelTail x ≤ 2 * Real.exp ((-1/2)*x) := by
  apply (kernelTail_le x).trans
  gcongr
  linarith [le_abs_self x]

theorem tail_integrable (x : ℝ) : IntegrableOn kernelTail (Ioi x) := by
  apply ((integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ) < 0) x).const_mul 2).mono'
    continuous_kernelTail.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (kernelTail_pos t).le]
    exact tail_dominated t

theorem kernelTail_error (x : ℝ) :
    |(∫ y in (0:ℝ)..x, kernelTail y) - Real.pi^2/6| ≤ 4 * Real.exp (-(x/2)) := by
  have he := intervalIntegral.integral_interval_add_Ioi (tail_integrable 0) (tail_integrable x)
  rw [← integral_kernelTail_half,← he,sub_add_cancel_left,abs_neg,
    abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi (fun t _ => (kernelTail_pos t).le))]
  apply le_trans (b := ∫ y in Ioi x, 2 * Real.exp ((-1/2)*y))
  · exact setIntegral_mono_on (tail_integrable x)
      ((integrableOn_exp_mul_Ioi (by norm_num : (-1/2:ℝ) < 0) x).const_mul 2)
      measurableSet_Ioi (fun t _ => tail_dominated t)
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num)]
  exact le_of_eq (by ring_nf)

theorem tail_two_sides {R : ℝ} (hr : 0 ≤ R) (z : ℝ) :
    |(∫ x in (z-R)..(z+R), kernelTail x) - Real.pi^2/3| ≤
      8 * Real.exp (-(R/4)) * Real.exp (|z|/2) := by
  have hi (x y : ℝ) := continuous_kernelTail.intervalIntegrable x y (μ := volume)
  have hs : (∫ x in (0:ℝ)..(R-z), kernelTail x) = ∫ x in (z-R)..0, kernelTail x := by
    have he := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := R-z) kernelTail
    simpa only [neg_zero,neg_sub,kernelTail,abs_neg] using he
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ 0) (hi _ _),← hs]
  have h₁ := (kernelTail_error (R-z)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show -((R-z)/2) ≤ -(R/4) + |z|/2 by linarith [le_abs_self z]))
      (by norm_num : (0:ℝ) ≤ 4))
  have h₂ := (kernelTail_error (z+R)).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (show -((z+R)/2) ≤ -(R/4) + |z|/2 by linarith [neg_le_abs z]))
      (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_assoc,← Real.exp_add,abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem posPart_half_error {R : ℝ} (hr : 0 ≤ R) (z : ℝ) :
    |(∫ x in (z-R)..(z+R), max x 0) - (z+R)^2/2| ≤
      16 * Real.exp (-(R/4)) * Real.exp (|z|/2) := by
  rcases le_total |z| R with h|h
  · rw [posPart_exact h,sub_self,abs_zero]
    positivity
  apply (posPart_error hr z).trans
  rw [mul_assoc,← Real.exp_add]
  have he := sq_le_exp_half (z/2)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at he
  linarith only [he,Real.exp_le_exp.mpr (show |z|/2/2 ≤ -(R/4)+|z|/2 by linarith)]

def fullOffset (R : ℝ) := R^2/2 + Real.pi^2/3

theorem kernel_integral_half {R : ℝ} (hr : 0 ≤ R) (z : ℝ) :
    |(∫ t in (-R)..R, shiftKernel (z-t)) - (z^2/2 + R*z + fullOffset R)| ≤
      24 * Real.exp (-(R/4)) * Real.exp (|z|/2) := by
  have he : (∫ t in (-R)..R, shiftKernel (z-t)) =
      (∫ x in (z-R)..(z+R), max x 0) + ∫ x in (z-R)..(z+R), kernelTail x := by
    rw [intervalIntegral.integral_comp_sub_left,sub_neg_eq_add]
    simp_rw [shiftKernel_split]
    exact intervalIntegral.integral_add ((continuous_id.max continuous_const).intervalIntegrable _ _)
      (continuous_kernelTail.intervalIntegrable _ _)
  rw [he,abs_le,fullOffset]
  have ha := abs_le.mp (posPart_half_error hr z)
  have hb := abs_le.mp (tail_two_sides hr z)
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

end StrongAdditivity
