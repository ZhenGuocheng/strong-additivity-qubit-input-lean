import StrongAdditivity.LogisticFactors
import StrongAdditivity.FrequencyScalar
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # Euler beta integrals for the logistic density and its square root -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Frequency

/-- Angular frequency convention, with no factor of 2π in the phase. -/
def transform (f : ℝ → ℝ) (t : ℝ) := ∫ x : ℝ, wave (-t) x * (f x : ℂ)

def betaProfile (s x : ℝ) := Real.exp (s * Real.log (logistic x))

def betaField (s t y : ℝ) :=
  (y : ℂ) ^ ((s:ℂ)-Complex.I*t-1) * (1-(y:ℂ)) ^ ((s:ℂ)+Complex.I*t-1)

theorem profile_half : betaProfile (1/2) = bell := by
  ext x
  rw [betaProfile,← bell_sq,Real.log_pow]
  norm_num
  rw [show (1/2:ℝ) * (2*Real.log (bell x)) = Real.log (bell x) by ring,
    Real.exp_log (bell_pos x)]

theorem profile_one : betaProfile 1 = logistic := by
  ext x
  rw [betaProfile,one_mul,Real.exp_log (logistic_pos x)]

theorem beta_substitution (s t x : ℝ) :
    logistic x • betaField s t (Real.sigmoid x) =
    wave (-t) x * (betaProfile s x : ℂ) := by
  have hp := Real.sigmoid_pos x
  have hm := sub_pos.mpr (Real.sigmoid_lt_one x)
  have hp' : (Real.sigmoid x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have hm' : 1-(Real.sigmoid x : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub]
    exact Complex.ofReal_ne_zero.mpr hm.ne'
  have h : Real.log (logistic x) =
      Real.log (Real.sigmoid x) + Real.log (1-Real.sigmoid x) := Real.log_mul hp.ne' hm.ne'
  rw [betaField,Complex.cpow_def_of_ne_zero hp',Complex.cpow_def_of_ne_zero hm',
    Complex.real_smul,← Complex.ofReal_log hp.le,
    show Complex.log (1-(Real.sigmoid x:ℂ)) = ↑(Real.log (1-Real.sigmoid x)) by
      rw [Complex.ofReal_log hm.le,Complex.ofReal_sub,Complex.ofReal_one],
    show (logistic x : ℂ) = Complex.exp (Real.log (logistic x)) by
      rw [← Complex.ofReal_exp,Real.exp_log (logistic_pos x)],
    wave,betaProfile,Complex.ofReal_exp,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add,h]
  congr 1
  push_cast
  have he := congrArg Complex.ofReal (sigmoid_logs x)
  rw [Complex.ofReal_sub] at he
  linear_combination -(Complex.I * (t:ℂ)) * he

theorem transform_beta (s t : ℝ) :
    transform (betaProfile s) t =
      Complex.betaIntegral ((s:ℂ)-Complex.I*t) ((s:ℂ)+Complex.I*t) := by
  rw [Complex.betaIntegral,intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo]
  change transform _ _ = ∫ y in Ioo (0:ℝ) 1, betaField s t y
  rw [sigmoid_substitution,transform]
  exact integral_congr_ae (Eventually.of_forall fun x => (beta_substitution s t x).symm)

theorem betaProfile_integrable {s : ℝ} (hs : 0 < s) : Integrable (betaProfile s) := by
  have hi : IntervalIntegrable (betaField s 0) volume 0 1 :=
    Complex.betaIntegral_convergent (by simpa using hs) (by simpa using hs)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one,integrableOn_Ioc_iff_integrableOn_Ioo,
    sigmoid_integrability] at hi
  simp only [beta_substitution,neg_zero,wave_zero,one_mul] at hi
  simpa using hi.re

end StrongAdditivity.IntegralProbe.Harmonic
