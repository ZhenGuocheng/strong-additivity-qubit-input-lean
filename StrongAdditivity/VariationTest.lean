import StrongAdditivity.ExponentialTests
import Mathlib.MeasureTheory.VectorMeasure.Variation.SignedMeasure
import Mathlib.MeasureTheory.VectorMeasure.Integral

/-! # Bounding a signed integral by its weighted total variation -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

theorem signed_estimate {μ : SignedMeasure ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hi : Integrable SVDBasis.halfWeight μ.totalVariation) (hf : Continuous f)
    (hb : ∀ z, |f z| ≤ c * SVDBasis.halfWeight z) :
    |∫ᵛ z, f z ∂<•μ| ≤ c * ∫ z, SVDBasis.halfWeight z ∂μ.totalVariation := by
  rw [SignedMeasure.totalVariation_eq_variation] at hi ⊢
  have hle (z : ℝ) : ‖f z‖ ≤ c * SVDBasis.halfWeight z := by
    rw [Real.norm_eq_abs]
    exact hb z
  have hw : Integrable f μ.variation :=
    (hi.const_mul c).mono' hf.aestronglyMeasurable (Eventually.of_forall hle)
  rw [← Real.norm_eq_abs]
  apply VectorMeasure.norm_integral_le_integral_norm.trans
  rw [ContinuousLinearMap.opNorm_flip,ContinuousLinearMap.opNorm_lsmul,one_mul,
    ← integral_const_mul]
  exact integral_mono hw.norm (hi.const_mul c) hle

end StrongAdditivity.IntegralProbe
