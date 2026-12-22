import StrongAdditivity.ProbeTrial
import Mathlib.MeasureTheory.Integral.Prod

/-! # Compact coefficient families and integrable parameter weights -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {U X : Type} [TopologicalSpace U] [CompactSpace U]
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {weight : X → ℝ} {param : X → U}

theorem integrate_compact (hw : Integrable weight μ) (hp : Continuous param)
    {f : U → ℝ} (hf : Continuous f) :
    Integrable (fun x => weight x * f (param x)) μ := by
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  apply (hw.mul_const b).mono (hw.aestronglyMeasurable.mul
    (hf.comp hp).aestronglyMeasurable)
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply,Function.comp_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left ((hb _ (mem_univ _)).trans (le_abs_self b)) (norm_nonneg _)

theorem integrate_window (hw : Integrable weight μ) (hp : Continuous param)
    {f : U × ℝ → ℝ} (hf : Continuous f) (R : ℝ) :
    Integrable (fun x : X × ℝ => weight x.1 * f (param x.1,x.2))
      (μ.prod (volume.restrict (Ioc (-R) R))) := by
  obtain ⟨b,hb⟩ := (isCompact_univ.prod (isCompact_Icc (a := -R) (b := R))).exists_bound_of_continuousOn
    hf.continuousOn
  have hx := hw.comp_fst (volume.restrict (Ioc (-R) R))
  have hc : Continuous (fun x : X × ℝ => f (param x.1,x.2)) :=
    hf.comp ((hp.comp continuous_fst).prodMk continuous_snd)
  apply (hx.mul_const b).mono (hx.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  have ht : ∀ᵐ x ∂μ.prod (volume.restrict (Ioc (-R) R)), x.2 ∈ Ioc (-R) R :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht] with x h
  simp only [Pi.mul_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left ((hb _ ⟨mem_univ _,h.1.le,h.2⟩).trans
    (le_abs_self b)) (norm_nonneg _)

variable [SFinite μ]

theorem swap_window (hw : Integrable weight μ) (hp : Continuous param)
    {f : U × ℝ → ℝ} (hf : Continuous f) {R : ℝ} (hr : 0 ≤ R) :
    Integrable (fun x => weight x * ∫ t in (-R)..R, f (param x,t)) μ ∧
    IntervalIntegrable (fun t => ∫ x, weight x * f (param x,t) ∂μ) volume (-R) R ∧
    (∫ x, weight x * (∫ t in (-R)..R, f (param x,t)) ∂μ) =
      ∫ t in (-R)..R, ∫ x, weight x * f (param x,t) ∂μ := by
  have hn : -R ≤ R := by linarith
  have hi := integrate_window hw hp hf R
  simp only [intervalIntegral.integral_of_le hn,
    intervalIntegrable_iff_integrableOn_Ioc_of_le hn,← integral_const_mul]
  exact ⟨hi.integral_prod_left,hi.integral_prod_right,integral_integral_swap
    (f := fun x t => weight x * f (param x,t)) hi⟩

end StrongAdditivity.IntegralProbe
