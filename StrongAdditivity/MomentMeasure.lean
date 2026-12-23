import StrongAdditivity.MomentComparison
import StrongAdditivity.MomentCut

/-! # The Riesz measure is finite and has a full exponential moment -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped CompactlySupported ENNReal
namespace MomentRule
open MomentCut
variable {L : (ℝ → ℝ) → ℝ} (h : MomentRule L) {f : ℝ → ℝ}
include h

theorem exp_integrable : Integrable (fun z => Real.exp |z|) h.measure := by
  let _ := h.measure_compact
  let e := fun z : ℝ => Real.exp |z|
  have he : Continuous e := continuous_id.abs.rexp
  have hpos (z : ℝ) : 0 ≤ e z := (Real.exp_pos _).le
  apply (lintegral_ofReal_ne_top_iff_integrable he.aestronglyMeasurable
    (Eventually.of_forall hpos)).mp
  apply ne_top_of_le_ne_top (show ENNReal.ofReal (L e) ≠ ∞ from ENNReal.ofReal_ne_top)
  let f := fun n z => ENNReal.ofReal (truncate he n z)
  have hm (n) : Measurable (f n) := (truncate he n).continuous.measurable.ennreal_ofReal
  have hi : Monotone f := by
    intro i j hij z
    apply ENNReal.ofReal_le_ofReal
    rw [truncate_apply,truncate_apply]
    exact mul_le_mul_of_nonneg_right (min_le_min le_rfl (max_le_max le_rfl
      (sub_le_sub (add_le_add (Nat.cast_le.mpr hij) le_rfl) le_rfl))) (hpos z)
  have hs (z : ℝ) : ENNReal.ofReal (e z) = ⨆ n, f n z := by
    refine le_antisymm ?_ (iSup_le fun n => ENNReal.ofReal_le_ofReal ?_)
    · obtain ⟨n,hn⟩ := (MomentCut.exact he z).exists
      exact le_iSup_of_le n (le_of_eq (congrArg ENNReal.ofReal hn.symm))
    rw [truncate_apply]
    exact mul_le_of_le_one_left (hpos _) (taper_range n z).2
  simp_rw [hs]
  rw [lintegral_iSup hm hi]
  apply iSup_le
  intro n
  have hnn (z : ℝ) : 0 ≤ truncate he n z :=
    mul_nonneg (taper_range n z).1 (hpos z)
  have hit : Integrable (fun z => truncate he n z) h.measure :=
    (truncate he n).continuous.integrable_of_hasCompactSupport
    (μ := h.measure) (truncate he n).hasCompactSupport
  unfold f
  rw [← ofReal_integral_eq_lintegral_ofReal hit (Eventually.of_forall hnn),h.compact_integral]
  apply ENNReal.ofReal_le_ofReal
  exact h.mono (.of_compact _) ExpTest.exp fun z =>
    mul_le_of_le_one_left (hpos _) (taper_range n z).2

theorem integrable (hf : ExpTest f) : Integrable f h.measure := by
  obtain ⟨c,_,hb⟩ := hf.bound
  exact (h.exp_integrable.const_mul c).mono' hf.cont.aestronglyMeasurable
    (Eventually.of_forall fun z => by simpa only [Real.norm_eq_abs] using hb z)

theorem finite : IsFiniteMeasure h.measure := by
  have hi := h.integrable (ExpTest.of_half (continuous_const (y := (1:ℝ))) zero_le_one
    (by intro z; simpa using one_le_half z))
  exact (integrable_const_iff.mp hi).resolve_left one_ne_zero

end MomentRule

end StrongAdditivity.IntegralProbe
