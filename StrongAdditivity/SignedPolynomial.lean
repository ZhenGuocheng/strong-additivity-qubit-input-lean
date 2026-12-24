import StrongAdditivity.MeasuredMoments

/-! # Cancellation of the constant in the signed kernel expansion -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {μ : SignedMeasure ℝ} {R : ℝ} {f : ℝ → ℝ} {c : ℝ}

theorem integrable_half_test (hi : Integrable SVDBasis.halfWeight μ.totalVariation)
    (hf : Continuous f) (hb : ∀ z, |f z| ≤ c * SVDBasis.halfWeight z) :
    μ.Integrable f := by
  rw [SignedMeasure.totalVariation_eq_variation] at hi
  apply (hi.const_mul c).mono' hf.aestronglyMeasurable
  exact Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z

theorem polynomial_envelope (R z : ℝ) :
    |polynomial R z| ≤ (4+2*|R|+|fullOffset R|) * SVDBasis.halfWeight z := by
  have h₁ := mul_le_mul_of_nonneg_left (id_le_half z) (abs_nonneg R)
  have h₂ := le_mul_of_one_le_right (abs_nonneg (fullOffset R)) (one_le_half z)
  unfold polynomial
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ z^2/2)]
  unfold SVDBasis.halfWeight at h₁ h₂ ⊢
  linarith only [h₁,h₂,sq_le_exp_half z]

theorem kernel_envelope (hr : 0 ≤ R) (z : ℝ) :
    |kernelIntegral R z| ≤
      (24*Real.exp (-(R/4)) + (4+2*|R|+|fullOffset R|)) * SVDBasis.halfWeight z := by
  rw [add_mul]
  calc
    _ = |kernelIntegral R z - polynomial R z + polynomial R z| := by rw [sub_add_cancel]
    _ ≤ _ := (abs_add_le _ _).trans
      (add_le_add (kernel_integral_half hr z) (polynomial_envelope R z))

/-- Integration of the quadratic term against a signed measure of mass zero. -/
theorem quadratic_integral (hi : Integrable SVDBasis.halfWeight μ.totalVariation)
    (hm : (∫ᵛ _ : ℝ, (1:ℝ) ∂<•μ) = 0) (R : ℝ) :
    (∫ᵛ z, polynomial R z ∂<•μ) =
      (∫ᵛ z, z^2 ∂<•μ)/2 + R*(∫ᵛ z, z ∂<•μ) := by
  have h₂ : μ.Integrable (fun z => z^2) :=
    integrable_half_test hi (continuous_id.pow 2) (c := 8) fun z => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact sq_le_exp_half z
  have h₁ : μ.Integrable (fun z => z) := integrable_half_test hi continuous_id id_le_half
  have h₀ : μ.Integrable (fun _ => (1:ℝ)) := integrable_half_test hi continuous_const
    (c := 1) (fun z => by simpa using one_le_half z)
  have he : polynomial R =
      (2:ℝ)⁻¹ • (fun z : ℝ => z^2) + R • (fun z => z) + fullOffset R • (fun _ => (1:ℝ)) := by
    funext z
    simp only [polynomial,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,VectorMeasure.integral_add ((h₂.smul (2:ℝ)⁻¹).add (h₁.smul R)) (h₀.smul _),
    VectorMeasure.integral_add (h₂.smul (2:ℝ)⁻¹) (h₁.smul R),
    VectorMeasure.integral_smul,VectorMeasure.integral_smul,VectorMeasure.integral_smul,hm]
  simp only [smul_eq_mul]
  ring

end StrongAdditivity.IntegralProbe
