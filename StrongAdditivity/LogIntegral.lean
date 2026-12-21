import StrongAdditivity.TraceDerivative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # A compact integral for the logarithmic divided difference -/

noncomputable section
namespace StrongAdditivity
open Set MeasureTheory

def logLine (a t : ℝ) := 1 + t * (a - 1)

theorem logLine_pos {a t : ℝ} (ha : 0 < a) (ht : t ∈ Icc (0 : ℝ) 1) :
    0 < logLine a t := by
  unfold logLine
  rcases ht.1.eq_or_lt with h|h
  · simp [← h]
  · nlinarith [ht.2, mul_pos ha h]

theorem deriv_logLine (a t : ℝ) : HasDerivAt (logLine a) (a - 1) t := by
  simpa only [one_mul] using! (((hasDerivAt_id' t).mul_const (a-1)).const_add (1 : ℝ))

def logKernel (a b t : ℝ) := (logLine a t)⁻¹ * (logLine b t)⁻¹

theorem cont_logKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (logKernel a b) (Icc (0 : ℝ) 1) :=
  ((show Continuous (logLine a) by unfold logLine; fun_prop).continuousOn.inv₀
    (fun _ h => (logLine_pos ha h).ne')).mul
  ((show Continuous (logLine b) by unfold logLine; fun_prop).continuousOn.inv₀
    (fun _ h => (logLine_pos hb h).ne'))

theorem integral_logKernel {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ t in (0 : ℝ)..1, logKernel a b t) = dslope Real.log a b := by
  have hi := (cont_logKernel ha hb).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  by_cases h : b = a
  · subst b
    let f : ℝ → ℝ := fun t => t / logLine a t
    have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt f (logKernel a a t) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have hp := logLine_pos ha ht
      convert (hasDerivAt_id' t).div (deriv_logLine a t) hp.ne' using 1
      unfold logKernel
      field_simp
      unfold logLine
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
      dslope_same, (Real.hasDerivAt_log ha.ne').deriv]
    simp [f, logLine]
  · let f : ℝ → ℝ := fun t => (Real.log (logLine b t) - Real.log (logLine a t)) / (b-a)
    have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
        HasDerivAt f (logKernel a b t) t := by
      rw [uIcc_of_le zero_le_one] at ht
      have hp := logLine_pos ha ht
      have hq := logLine_pos hb ht
      convert (((deriv_logLine b t).log hq.ne').sub
        ((deriv_logLine a t).log hp.ne')).div_const (b-a) using 1
      unfold logKernel
      have hn := sub_ne_zero.mpr h
      field_simp
      unfold logLine
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
      dslope_of_ne _ h, slope_def_field]
    simp [f, logLine]

end StrongAdditivity
