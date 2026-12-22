import StrongAdditivity.WindowWaveBound

/-! # Moving both derivatives from the compact test wave onto the translated row kernel -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Frequency

theorem parts {u v u' v' : ℝ → ℂ}
    (hu : ∀ x, HasDerivAt u (u' x) x) (hv : ∀ x, HasDerivAt v (v' x) x)
    (hc : Continuous u') (hc' : Continuous v')
    (hu₀ : HasCompactSupport u) (hu₁ : HasCompactSupport u') :
    (∫ x, u' x * v x) = -∫ x, u x * v' x := by
  have cu := continuous_iff_continuousAt.mpr fun x => (hu x).continuousAt
  have cv := continuous_iff_continuousAt.mpr fun x => (hv x).continuousAt
  have hm := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := u) (v := v) (u' := u') (v' := v') (fun x _ => hu x) (fun x _ => hv x)
    ((cu.mul hc').integrable_of_hasCompactSupport hu₀.mul_right)
    ((hc.mul cv).integrable_of_hasCompactSupport hu₁.mul_right)
    ((cu.mul cv).integrable_of_hasCompactSupport hu₀.mul_right)
  rw [hm,neg_neg]

theorem translate_deriv {u v : ℝ → ℝ} (h : ∀ x, HasDerivAt u (v x) x) (z x : ℝ) :
    HasDerivAt (fun y => (u (y+z) : ℂ)) (v (x+z) : ℂ) x := by
  simpa only [Function.comp_def,mul_one] using!
    ((h (x+z)).comp x ((hasDerivAt_id' x).add_const z)).ofReal_comp

theorem test_parts {D : ℝ} (hd : 1 ≤ D) (t z : ℝ) :
    (∫ x, testWave₂ D t x * (shiftKernel (x+z) : ℂ)) =
      ∫ x, testWave D t x * (secondKernel (x+z) : ℂ) := by
  have h₀ := supported_compact (f := testWave D t) (D := D)
    (fun _ h => (testWave_support hd t h).1)
  have h₁ := supported_compact (f := testWave₁ D t) (D := D)
    (fun _ h => (testWave_support hd t h).2.1)
  have h₂ := supported_compact (f := testWave₂ D t) (D := D)
    (fun _ h => (testWave_support hd t h).2.2)
  have he := parts (testWave_second D t) (translate_deriv shift_first z) (testWave₂_cont D t)
    (Complex.continuous_ofReal.comp (first_cont.comp (continuous_id.add continuous_const))) h₁ h₂
  have hf := parts (testWave_deriv D t) (translate_deriv first_second z) (testWave₁_cont D t)
    (Complex.continuous_ofReal.comp (second_cont.comp (continuous_id.add continuous_const))) h₀ h₁
  rw [he,hf,neg_neg]

end StrongAdditivity.IntegralProbe.Harmonic
