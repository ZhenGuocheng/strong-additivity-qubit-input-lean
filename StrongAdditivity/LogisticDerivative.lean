import StrongAdditivity.KernelConvolution
import StrongAdditivity.EulerMultipliers
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiation under the integral and integration by parts for k″ -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Real

def firstKernel (x : ℝ) := ∫ y : ℝ, sigmoid (x+y) * logistic y
def secondKernel (x : ℝ) := ∫ y : ℝ, logistic y * logistic (x-y)

theorem logistic_le (x : ℝ) : logistic x ≤ sigmoid x :=
  mul_le_of_le_one_right (sigmoid_pos x).le (sub_le_self _ (sigmoid_pos x).le)

theorem shifted_integrable (x : ℝ) :
    Integrable (fun y => sigmoid (x+y) * logistic y) := by
  refine logistic_integrable.mono'
    ((continuous_sigmoid.comp (continuous_const.add continuous_id)).mul
      logistic_cont).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (mul_pos (sigmoid_pos _) (logistic_pos _)).le]
  exact mul_le_of_le_one_left (logistic_pos y).le (sigmoid_le_one _)

theorem sigmoid_shift_deriv (a b : ℝ) :
    HasDerivAt (fun z => sigmoid (z+b)) (logistic (a+b)) a := by
  simpa only [Function.comp_def,mul_one] using!
    (logistic_deriv (a+b)).comp a ((hasDerivAt_id' a).add_const b)

theorem shift_first (x : ℝ) : HasDerivAt shiftKernel (firstKernel x) x := by
  let F := fun z y => sigmoid (z+y) * (1-sigmoid y)
  let D := fun z y => logistic (z+y) * (1-sigmoid y)
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) (x₀ := x) (Iio_mem_nhds (lt_add_one x))
    (Eventually.of_forall fun z => (show Continuous (F z) from
      (continuous_sigmoid.comp (continuous_const.add continuous_id)).mul
        (continuous_const.sub continuous_sigmoid)).aestronglyMeasurable)
    (shift_convolution x).1
    (show Continuous (D x) from (logistic_cont.comp (continuous_const.add continuous_id)).mul
      (continuous_const.sub continuous_sigmoid)).aestronglyMeasurable
    (by
      filter_upwards with y z hz
      have hp := sub_nonneg.mpr (sigmoid_le_one y)
      rw [Real.norm_of_nonneg (mul_nonneg (logistic_pos _).le hp)]
      exact mul_le_mul_of_nonneg_right ((logistic_le _).trans
        (sigmoid_le (add_le_add (mem_Iio.mp hz).le le_rfl))) hp)
    (shift_convolution (x+1)).1
    (by
      filter_upwards with y z _
      exact (sigmoid_shift_deriv z y).mul_const _)
  have hp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun y => sigmoid (x+y)) (v := fun y => 1 - sigmoid y)
    (u' := fun y => logistic (x+y)) (v' := fun y => -logistic y)
    (fun y _ => by simpa only [Function.comp_def,mul_one] using!
      (logistic_deriv (x+y)).comp y ((hasDerivAt_id' y).const_add x))
    (fun y _ => by simpa using! (logistic_deriv y).const_sub 1)
    (by simpa only [Pi.mul_def,mul_neg] using! (shifted_integrable x).neg)
    hi.1 (shift_convolution x).1
  simp only [mul_neg,integral_neg,neg_inj] at hp
  have hh : (fun z => ∫ y, F z y) = shiftKernel :=
    funext fun z => (shift_convolution z).2
  have h := hi.2
  rw [hh] at h
  unfold firstKernel
  rw [hp]
  exact h

theorem first_second (x : ℝ) : HasDerivAt firstKernel (secondKernel x) x := by
  have hi := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y => sigmoid (z+y) * logistic y)
    (F' := fun z y => logistic (z+y) * logistic y) (x₀ := x) univ_mem
    (Eventually.of_forall fun z => ((continuous_sigmoid.comp
      (continuous_const.add continuous_id)).mul logistic_cont).aestronglyMeasurable)
    (shifted_integrable x)
    ((logistic_cont.comp (continuous_const.add continuous_id)).mul logistic_cont).aestronglyMeasurable
    (by
      filter_upwards with y z _
      rw [Real.norm_of_nonneg (mul_pos (logistic_pos _) (logistic_pos _)).le]
      exact mul_le_of_le_one_left (logistic_pos _).le ((logistic_le _).trans (sigmoid_le_one _)))
    logistic_integrable
    (by
      filter_upwards with y z _
      exact (sigmoid_shift_deriv z y).mul_const _)
  unfold secondKernel
  rw [← integral_neg_eq_self]
  simp only [logistic_even,sub_neg_eq_add]
  have hh (y : ℝ) : logistic y * logistic (x+y) = logistic (x+y) * logistic y := mul_comm _ _
  simp_rw [hh]
  exact hi.2

end StrongAdditivity.IntegralProbe.Harmonic
