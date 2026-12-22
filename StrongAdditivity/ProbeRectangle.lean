import StrongAdditivity.DefectIntegrable

/-! # Restriction of the weighted residual to a shrinking rectangle -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {D δ C P : ℝ} {f : ℝ → ℝ} {q : Parameter → ℝ}

def rectangle (D δ : ℝ) : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioc (-D) D)).prod (volume.restrict (Ioc δ (2*δ)))

instance (D δ : ℝ) : IsFiniteMeasure (rectangle D δ) := by
  unfold rectangle
  infer_instance

theorem rect_le (hδ : 0 ≤ δ) (hδ' : 2*δ ≤ 1/2) : rectangle D δ ≤ parameterMeasure :=
  Measure.prod_mono Measure.restrict_le_self
    (Measure.restrict_mono (Ioc_subset_Ioc hδ hδ') le_rfl)

theorem rect_ae (D δ : ℝ) :
    ∀ᵐ p ∂rectangle D δ, |p.1| ≤ D ∧ p.2 ∈ Ioc δ (2*δ) := by
  rw [rectangle,Measure.prod_restrict]
  filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp
  exact ⟨abs_le.mpr ⟨hp.1.1.le,hp.1.2⟩,hp.2⟩

theorem rect_integrable (hf : Continuous f) (D δ : ℝ) :
    Integrable (fun p => f p.1) (rectangle D δ) :=
  hf.integrableOn_Ioc.integrable.comp_fst _

theorem rect_integral (hf : Continuous f) (D : ℝ) (hδ : 0 ≤ δ) :
    (∫ p, f p.1 ∂rectangle D δ) = δ * ∫ c in Ioc (-D) D, f c := by
  have hi := rect_integrable hf D δ
  unfold rectangle at *
  rw [integral_prod _ hi]
  simp only [setIntegral_const,Real.volume_real_Ioc_of_le (show δ ≤ 2*δ by linarith),
    show 2*δ-δ = δ by ring,smul_eq_mul,integral_const_mul]

theorem rect_constant (hd : 0 ≤ D) (hδ : 0 ≤ δ) (c : ℝ) :
    (∫ _p, c ∂rectangle D δ) = δ * (2*D) * c := by
  have he := rect_integral (continuous_const (y := c)) D hδ
  rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith),smul_eq_mul] at he
  exact he.trans (by ring)

end StrongAdditivity.IntegralProbe
