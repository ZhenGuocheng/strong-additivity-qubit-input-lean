import StrongAdditivity.FourierBeta
import Mathlib.Analysis.Convolution

/-! # Fourier transform of a convolution with the angular frequency convention -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open MeasureTheory Filter Topology
open scoped Real

open Frequency

theorem wave_sum (t x y : ℝ) : wave t (x+y) = wave t x * wave t y := by
  simp [wave,mul_add,Complex.exp_add]

theorem wave_cont (t : ℝ) : Continuous (wave t) := by unfold wave; fun_prop

theorem wave_integrable {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    Integrable fun x => wave (-t) x * (f x:ℂ) := by
  refine hf.norm.mono' ((wave_cont _).aestronglyMeasurable.mul
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable)) ?_
  filter_upwards with x
  simp

theorem transform_product {f : ℝ → ℝ} (hf : Integrable f) (t : ℝ) :
    transform (fun x => ∫ y : ℝ, f y * f (x-y)) t = transform f t ^ 2 := by
  let g (x : ℝ) := wave (-t) x * (f x:ℂ)
  have hg : Integrable g := wave_integrable hf t
  have hi := hg.convolution_integrand (ContinuousLinearMap.mul ℂ ℂ) hg
  change Integrable (fun p : ℝ × ℝ => g p.2 * g (p.1-p.2)) (volume.prod volume) at hi
  have he (x y : ℝ) :
      wave (-t) x * ((f y * f (x-y):ℝ):ℂ) = g y * g (x-y) := by
    unfold g
    rw [Complex.ofReal_mul,mul_mul_mul_comm (wave _ y),← wave_sum,add_sub_cancel]
  unfold transform
  simp_rw [← integral_complex_ofReal,← integral_const_mul,he]
  rw [integral_integral_swap (f := fun x y => g y * g (x-y)) hi]
  simp only [integral_const_mul,integral_sub_right_eq_self,integral_mul_const,sq]
  rfl

end StrongAdditivity.IntegralProbe.Harmonic
