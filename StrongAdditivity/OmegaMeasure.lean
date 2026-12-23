import StrongAdditivity.SignedRules
import StrongAdditivity.VariationTest
import StrongAdditivity.SpectralRules
import StrongAdditivity.SpectralTests

/-! # The signed spectral measure and its weighted total variation -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {F : Average I}
variable {Y D T : I → CMatrix A} {p r : ℝ} {S : GainMap I} {f g : ℝ → ℝ}

namespace Directions
variable (h : Directions P Y D T r p) (hf : Functional P F)

/-- The individual contributions minus the combined one, averaged over the
continuous regularized functional. -/
def omega (h : Directions P Y D T r p) (hf : Functional P F) : SignedMeasure ℝ :=
  (blocks hf Y D).difference (h.joint hf)

theorem omega_integral (hu : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z, |f z| ≤ c * SVDBasis.halfWeight z) :
    ∫ᵛ z, f z ∂<•(h.omega hf) = integralOmega F Y D f :=
  ((blocks hf Y D).difference_integral (h.joint hf) hu hc hb).trans
    (h.split_omega hf (.of_half hu hc hb)).symm

theorem omega_integrable :
    Integrable SVDBasis.halfWeight (h.omega hf).totalVariation :=
  (blocks hf Y D).variation_integrable (h.joint hf)

/-- The total variation satisfies the half-exponential estimate of Section S4. -/
theorem expmoment :
    ∫ z, SVDBasis.halfWeight z ∂(h.omega hf).totalVariation ≤
      (2*(Fintype.card I : ℝ)+28*r) * IntegralProbe.mass F :=
  ((blocks hf Y D).variation_estimate (h.joint hf)).trans (h.half_sum hf)

include h hf in
theorem measured_bound {c : ℝ} (hc : 0 ≤ c)
    (ht : Test P (spectralGap Y D f)) (hu : Test P (spectralGap Y D g))
    (hw : Continuous (fun z => f z - g z)) (hb : ∀ z, |f z - g z| ≤ c * SVDBasis.halfWeight z) :
    |integralOmega F Y D f - integralOmega F Y D g| ≤
      c * (2*(Fintype.card I : ℝ)+28*r) * IntegralProbe.mass F := by
  have he := signed_estimate (h.omega_integrable hf) hw hb
  rw [h.omega_integral hf hw hc hb] at he
  have hi : spectralGap Y D (fun z => f z - g z) =
      fun S => spectralGap Y D f S - spectralGap Y D g S := by
    funext S
    have hs : (fun z => f z - g z) = (fun z => f z + -1 * g z) := by
      funext z
      ring
    rw [hs,spectral_add,spectral_scale,neg_one_mul,sub_eq_add_neg]
  rw [integralOmega,hi,hf.sub ht hu,neg_sub] at he
  rw [integralOmega,integralOmega,neg_sub_neg,mul_assoc c]
  exact he.trans (mul_le_mul_of_nonneg_left (h.expmoment hf) hc)

end Directions

end StrongAdditivity.IntegralProbe
