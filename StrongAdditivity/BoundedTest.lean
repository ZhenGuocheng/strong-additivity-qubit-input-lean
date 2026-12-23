import StrongAdditivity.KernelAverage

/-! # Bounded Borel tests of the coefficient parameters -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set

variable {U : Type} [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U]
    {f g : U → ℝ}

/-- The functions to be averaged are bounded Borel functions on each parameter set. -/
structure BoundedTest (f : U → ℝ) : Prop where
  measurable : Measurable f
  bound : ∃ b : ℝ, ∀ x, |f x| ≤ b

namespace BoundedTest
omit [TopologicalSpace U] [BorelSpace U] in
theorem const (b : ℝ) : BoundedTest (fun _ : U => b) :=
  ⟨measurable_const, |b|, fun _ => le_rfl⟩

theorem of_continuous [CompactSpace U] (h : Continuous f) : BoundedTest f := by
  obtain ⟨b,hb⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.measurable,b,fun x => (Real.norm_eq_abs _).symm.trans_le (hb x (mem_univ x))⟩

omit [TopologicalSpace U] [BorelSpace U] in
theorem add (hf : BoundedTest f) (hg : BoundedTest g) :
    BoundedTest (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf.bound
  obtain ⟨b,hb⟩ := hg.bound
  exact ⟨hf.measurable.add hg.measurable,a+b,fun x =>
    (abs_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

omit [TopologicalSpace U] [BorelSpace U] in
theorem scale (hf : BoundedTest f) (c : ℝ) :
    BoundedTest (fun x => c * f x) := by
  obtain ⟨a,ha⟩ := hf.bound
  exact ⟨measurable_const.mul hf.measurable,|c| * a,fun x =>
    (abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left (ha x) (abs_nonneg _))⟩

omit [TopologicalSpace U] [BorelSpace U] in
theorem sub (hf : BoundedTest f) (hg : BoundedTest g) :
    BoundedTest (fun x => f x - g x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem product {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {w : X → ℝ} {p : X → U}
    (hf : BoundedTest f) (hw : Integrable w μ) (hp : Continuous p) :
    Integrable (fun x => w x * f (p x)) μ := by
  obtain ⟨b,hb⟩ := hf.bound
  apply (hw.mul_const b).mono (hw.aestronglyMeasurable.mul
    (hf.measurable.comp hp.measurable).aestronglyMeasurable)
  refine Eventually.of_forall fun x => ?_
  simp only [Pi.mul_apply,Function.comp_apply,norm_mul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((hb _).trans (le_abs_self b)) (abs_nonneg _)

end BoundedTest

end StrongAdditivity.IntegralProbe
