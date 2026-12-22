import StrongAdditivity.FourierBeta

/-! # Reflection formulas and the values of both elementary transforms -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Complex

theorem transform_bell (t : ℝ) :
    transform bell t = ((π / Real.cosh (π*t) : ℝ) : ℂ) := by
  rw [← profile_half,transform_beta,betaIntegral_eq_Gamma_mul_div _ _ (by norm_num) (by norm_num)]
  push_cast
  let s : ℂ := 1/2-I*t
  have ha : (1:ℂ)/2+I*t = 1-s := by unfold s; ring
  have hb : (π:ℂ)*s = π/2 - ((π:ℂ)*t)*I := by unfold s; ring
  change Gamma s * Gamma (1/2+I*t) / Gamma (s+(1/2+I*t)) = _
  rw [ha,show s+(1-s) = 1 by ring,Gamma_one,div_one,Gamma_mul_Gamma_one_sub,hb,
    sin_pi_div_two_sub,cos_mul_I]

def sinhRatio (t : ℝ) := if t = 0 then 1 else π*t / Real.sinh (π*t)

theorem transform_logistic (t : ℝ) : transform logistic t = (sinhRatio t : ℂ) := by
  rw [← profile_one,transform_beta,betaIntegral_eq_Gamma_mul_div _ _ (by simp) (by simp)]
  push_cast
  rw [show (1:ℂ)-I*t+(1+I*t) = 1+1 by ring,Gamma_add_one _ one_ne_zero,Gamma_one,
    one_mul,div_one,sinhRatio]
  by_cases ht : t = 0
  · simp [ht]
  have hn : I*(t:ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr ht)
  rw [ite_eq_right ht,add_comm 1 (I*t),Gamma_add_one _ hn,← mul_assoc,mul_comm _ (I*t),
    mul_assoc,mul_comm (Gamma _),Gamma_mul_Gamma_one_sub,
    show (π:ℂ) * (I*t) = ((π:ℂ)*t)*I by ring,sin_mul_I]
  push_cast
  rw [← mul_div_assoc,show I * (t:ℂ) * π = ((π:ℂ)*t) * I by ring,
    mul_div_mul_right _ _ I_ne_zero]

theorem bell_integrable : Integrable bell :=
  profile_half ▸ (betaProfile_integrable (s := 1/2) (by norm_num))

theorem logistic_integrable : Integrable logistic :=
  profile_one ▸ (betaProfile_integrable (s := 1) (by norm_num))

end StrongAdditivity.IntegralProbe.Harmonic
