import StrongAdditivity.LogisticDerivative
import StrongAdditivity.FourierDecay
import StrongAdditivity.KernelTail

/-! # Parity, continuity and exponential decay of the transported kernels -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Real

theorem psi_cont : Continuous psi := by
  unfold psi
  exact (by fun_prop : Continuous (fun x : ℝ => exp (-x/2))).mul continuous_shiftKernel

theorem first_cont : Continuous firstKernel :=
  continuous_iff_continuousAt.mpr fun x => (first_second x).continuousAt

theorem second_cont : Continuous secondKernel := by
  unfold secondKernel
  refine continuous_of_dominated (fun x => (logistic_cont.mul
    (logistic_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
    ?_ logistic_integrable ?_
  · intro x
    filter_upwards with y
    rw [Real.norm_of_nonneg (mul_pos (logistic_pos _) (logistic_pos _)).le]
    exact mul_le_of_le_one_right (logistic_pos _).le ((logistic_le _).trans (sigmoid_le_one _))
  · filter_upwards with y
    exact continuous_const.mul (logistic_cont.comp (continuous_id.sub continuous_const))

theorem psi_even (x : ℝ) : psi (-x) = psi x := by
  by_cases hx : x = 0
  · simp [hx]
  rw [psi_sinh (neg_ne_zero.mpr hx),psi_sinh hx,show -x/2=-(x/2) by ring,Real.sinh_neg,mul_neg,neg_div_neg_eq]

theorem shift_balance (x : ℝ) : shiftKernel (-x) + x = shiftKernel x := by
  rw [shiftKernel_split,shiftKernel_split,kernelTail,kernelTail,abs_neg]
  cases le_total 0 x with
  | inl h => rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]; ring
  | inr h => rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]; ring

theorem second_even (x : ℝ) : secondKernel (-x) = secondKernel x := by
  unfold secondKernel
  conv_lhs => rw [← integral_neg_eq_self]
  simp only [logistic_even]
  apply integral_congr_ae
  filter_upwards with y
  rw [show -x - -y = -(x-y) by ring,logistic_even]

theorem psi_decay (x : ℝ) : |psi x| ≤ 8 * exp (-|x|/4) := by
  rw [← psi_convolution]
  exact (convolution_decay (fun y => (bell_pos y).le) bell_cont bell_le x).2

theorem second_decay (x : ℝ) : |secondKernel x| ≤ 8 * exp (-|x|/4) :=
  (convolution_decay (fun y => (logistic_pos y).le) logistic_cont logistic_exp x).2

end StrongAdditivity.IntegralProbe.Harmonic
