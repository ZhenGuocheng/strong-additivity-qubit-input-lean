import StrongAdditivity.HalfTestIntegral
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! # The signed measure represented by a difference of positive moment rules -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped CompactlySupported

namespace MomentRule
variable {L K : (ℝ → ℝ) → ℝ} (h : MomentRule L) (k : MomentRule K)

def difference (h : MomentRule L) (k : MomentRule K) : SignedMeasure ℝ :=
  let _ := h.finite
  let _ := k.finite
  h.measure.toSignedMeasure - k.measure.toSignedMeasure

theorem variation_le : (h.difference k).variation ≤ h.measure + k.measure := by
  let _ := h.finite
  let _ := k.finite
  have ht := VectorMeasure.variation_sub_le (μ := h.measure.toSignedMeasure)
    (ν := k.measure.toSignedMeasure)
  rw [Measure.variation_toSignedMeasure,Measure.variation_toSignedMeasure] at ht
  exact ht

theorem variation_integrable :
    Integrable SVDBasis.halfWeight (h.difference k).totalVariation := by
  rw [SignedMeasure.totalVariation_eq_variation]
  exact ((h.integrable .half).add_measure (k.integrable .half)).mono_measure (h.variation_le k)

theorem variation_estimate :
    ∫ z, SVDBasis.halfWeight z ∂(h.difference k).totalVariation ≤
      L SVDBasis.halfWeight + K SVDBasis.halfWeight := by
  rw [SignedMeasure.totalVariation_eq_variation]
  apply (integral_mono_measure (h.variation_le k) (Eventually.of_forall fun z =>
    zero_le_one.trans (one_le_half z)) ((h.integrable .half).add_measure (k.integrable .half))).trans
  rw [integral_add_measure (h.integrable .half) (k.integrable .half),h.half_integral,k.half_integral]

theorem difference_integral {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z, |f z| ≤ c * SVDBasis.halfWeight z) :
    ∫ᵛ z, f z ∂<•(h.difference k) = L f - K f := by
  let _ := h.finite
  let _ := k.finite
  have hi : h.measure.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]
    exact h.integrable (.of_half hf hc hb)
  have hj : k.measure.toSignedMeasure.Integrable f := by
    rw [VectorMeasure.Integrable,Measure.variation_toSignedMeasure]
    exact k.integrable (.of_half hf hc hb)
  rw [difference,VectorMeasure.integral_sub_vectorMeasure hi hj,
    VectorMeasure.integral_toSignedMeasure,VectorMeasure.integral_toSignedMeasure,
    h.integral hf hc hb,k.integral hf hc hb]

end MomentRule

end StrongAdditivity.IntegralProbe
