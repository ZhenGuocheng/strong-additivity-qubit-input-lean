import StrongAdditivity.ShiftIntegration
import StrongAdditivity.ExponentialMoment

/-! # The lower bound on the signed second moment from scale integration -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {f g : GainMap I → ℝ} {F H : Average I}
variable {Y D T : I → CMatrix A} {p r l m R : ℝ} {S : GainMap I}
variable {b : ℝ} {C : CMatrix I}

def tailError (I : Type) [Fintype I] (p r m : ℝ) :=
  24*p^4*(2*(Fintype.card I : ℝ)+28*r)*m

namespace Directions
variable (h : Directions P Y D T r p) (hf : Functional P F) (hl : LogBounds P Y l m)
include h hf

include hl in
theorem scale_integral :
    |integralOmega F Y D (kernelIntegral (fullWindow p)) -
      (integralOmega F Y D (fun z => z^2)/2 + fullWindow p * integralOmega F Y D id)| ≤
      tailError I p r (IntegralProbe.mass F) := by
  rw [← h.polynomial_moments hl hf]
  have hw := h.measured_bound hf (by positivity : 0 ≤ 24*Real.exp (-(fullWindow p/4)))
    (h.kernel_test hl) (h.polynomial_test hl (fullWindow p))
    ((continuous_kernelIntegral _).sub (continuous_polynomial _))
    (kernel_integral_half (fullWindow_nonneg h.pos h.small))
  rw [fullWindow_tail h.pos] at hw
  exact hw

theorem signed_scale :
    |(∫ᵛ z, kernelIntegral (fullWindow p) z ∂<•(h.omega hf)) -
      ((∫ᵛ z, z^2 ∂<•(h.omega hf))/2 + fullWindow p * (∫ᵛ z, z ∂<•(h.omega hf)))| ≤
      tailError I p r (IntegralProbe.mass F) := by
  have hr := fullWindow_nonneg h.pos h.small
  have hi := h.omega_integrable hf
  have hk := integrable_half_test hi (continuous_kernelIntegral _) (kernel_envelope hr)
  have hg := integrable_half_test hi (continuous_polynomial _) (polynomial_envelope (fullWindow p))
  rw [← quadratic_integral hi (h.mass_zero hf),← VectorMeasure.integral_fun_sub hk hg]
  have hw := signed_estimate hi
    ((continuous_kernelIntegral (fullWindow p)).sub (continuous_polynomial (fullWindow p)))
    (kernel_integral_half hr)
  rw [fullWindow_tail h.pos] at hw
  apply hw.trans
  rw [tailError,mul_assoc (24*p^4)]
  exact mul_le_mul_of_nonneg_left (h.expmoment hf) (by positivity)

include hl in
/-- Integrating the shift inequality leaves the first two signed moments. -/
theorem second_moment_lower (he : Exact F) (hd : Dominated F C)
    (hb : 0 ≤ b) (hg : (blockCost C Y).re - value F Y ≤ b*p^112) :
    -(2 * fullWindow p * (secondError p r b (IntegralProbe.mass F) + pairingError F C Y D) +
      tailError I p r (IntegralProbe.mass F) + fullWindow p * (∫ᵛ z, z ∂<•(h.omega hf))) ≤
      (∫ᵛ z, z^2 ∂<•(h.omega hf))/2 := by
  have he' := h.signed_shift_lower hf hl he hd hb hg
  linarith only [he',(abs_le.mp (h.signed_scale hf)).2]

end Directions

end StrongAdditivity.IntegralProbe
