import StrongAdditivity.MeasuredMoments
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
include h hf hl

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

theorem second_moment_lower (he : Exact F) (hd : Dominated F C)
    (hb : 0 ≤ b) (hg : (blockCost C Y).re - value F Y ≤ b*p^112) :
    -(2 * fullWindow p * (secondError p r b (IntegralProbe.mass F) + pairingError F C Y D) +
      tailError I p r (IntegralProbe.mass F) + fullWindow p * integralOmega F Y D id) ≤
      integralOmega F Y D (fun z => z^2)/2 := by
  have he' := h.integrate_lower hf hl he hd hb hg
  rw [← h.kernel_identity hl hf] at he'
  linarith only [he',(abs_le.mp (h.scale_integral hf hl)).2]

end Directions

end StrongAdditivity.IntegralProbe
