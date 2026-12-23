import StrongAdditivity.ExponentialTests

/-! # Comparison of integrals with an exponential majorant -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {f g : ℝ → ℝ} {L : (ℝ → ℝ) → ℝ}

theorem ExpTest.scale (hf : ExpTest f) (a : ℝ) : ExpTest (fun z => a * f z) := by
  obtain ⟨c,hc,hh⟩ := hf.bound
  refine ⟨continuous_const.mul hf.cont,|a| * c,by positivity,fun z => ?_⟩
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hh z) (abs_nonneg _)

theorem ExpTest.add (hf : ExpTest f) (hg : ExpTest g) : ExpTest (fun z => f z + g z) := by
  obtain ⟨c,hc,hh⟩ := hf.bound
  obtain ⟨d,hd,hk⟩ := hg.bound
  refine ⟨hf.cont.add hg.cont,c+d,add_nonneg hc hd,fun z => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (hh z) (hk z))

theorem MomentRule.compare (h : MomentRule L) (hf : ExpTest f) (hg : ExpTest g) {c : ℝ}
    (hb : ∀ z, |f z - g z| ≤ c * Real.exp |z|) :
    |L f - L g| ≤ c * L (fun z => Real.exp |z|) := by
  have h₁ := h.mono hf (hg.add (ExpTest.exp.scale c)) fun z => by
    linarith only [(abs_le.mp (hb z)).2]
  have h₂ := h.mono hg (hf.add (ExpTest.exp.scale c)) fun z => by
    linarith only [(abs_le.mp (hb z)).1]
  rw [h.add hg (ExpTest.exp.scale c),h.smul ExpTest.exp] at h₁
  rw [h.add hf (ExpTest.exp.scale c),h.smul ExpTest.exp] at h₂
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

theorem MomentRule.measure_compact (h : MomentRule L) :
    IsFiniteMeasureOnCompacts h.measure := by
  unfold MomentRule.measure
  infer_instance

end StrongAdditivity.IntegralProbe
