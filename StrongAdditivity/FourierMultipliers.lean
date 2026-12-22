import StrongAdditivity.TransformProduct
import StrongAdditivity.LogisticDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # The two explicit multipliers and a common positive lower bound on a compact interval -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Frequency

theorem second_derivative : deriv (deriv shiftKernel) = secondKernel := by
  rw [show deriv shiftKernel = firstKernel from funext fun x => (shift_first x).deriv]
  exact funext fun x => (first_second x).deriv

theorem psi_transform (t : ℝ) :
    transform psi t = ((π^2 / Real.cosh (π*t)^2 : ℝ) : ℂ) := by
  rw [← funext psi_convolution,transform_product bell_integrable,transform_bell,
    ← Complex.ofReal_pow,div_pow]

theorem second_transform (t : ℝ) :
    transform secondKernel t = ((sinhRatio t ^ 2 : ℝ) : ℂ) := by
  rw [show secondKernel = (fun x => ∫ y, logistic y * logistic (x-y)) from rfl,
    transform_product logistic_integrable,transform_logistic,Complex.ofReal_pow]

theorem transform_cont {f : ℝ → ℝ} (hi : Integrable f) : Continuous (transform f) := by
  unfold transform
  refine continuous_of_dominated (fun t => (wave_integrable hi t).aestronglyMeasurable) ?_
    hi.norm ?_
  · intro t
    filter_upwards with x
    simp
  · filter_upwards with x
    unfold wave
    fun_prop

theorem sinhRatio_ne (t : ℝ) : sinhRatio t ≠ 0 := by
  unfold sinhRatio
  split
  · exact one_ne_zero
  next ht =>
    have hn := mul_ne_zero Real.pi_pos.ne' ht
    exact div_ne_zero hn (mt Real.sinh_eq_zero.mp hn)

theorem multipliers_lower {b : ℝ} (hb : 0 ≤ b) :
    ∃ a : ℝ, 0 < a ∧ ∀ t : ℝ, |t| ≤ b →
      a ≤ ‖transform psi t‖ ∧ a ≤ ‖transform secondKernel t‖ := by
  let f (t : ℝ) := min ‖transform psi t‖ ‖transform secondKernel t‖
  have h₁ : Continuous (transform psi) := by
    rw [← funext psi_convolution]
    exact transform_cont (bell_integrable.integrable_convolution
      (ContinuousLinearMap.mul ℝ ℝ) bell_integrable)
  have h₂ : Continuous (transform secondKernel) :=
    transform_cont (logistic_integrable.integrable_convolution
      (ContinuousLinearMap.mul ℝ ℝ) logistic_integrable)
  have hc : Continuous f := h₁.norm.min h₂.norm
  obtain ⟨s,_,hs⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (neg_le_self hb)) hc.continuousOn
  refine ⟨f s,?_,fun t ht => le_min_iff.mp (hs (abs_le.mp ht))⟩
  unfold f
  rw [psi_transform,second_transform]
  apply lt_min
  · exact norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr (div_ne_zero
      (pow_ne_zero _ Real.pi_pos.ne') (pow_ne_zero _ (Real.cosh_pos _).ne')))
  exact norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (sinhRatio_ne _)))

end StrongAdditivity.IntegralProbe.Harmonic
