import StrongAdditivity.MomentMeasure

/-! # Extending the spectral integral to continuous half-exponential tests -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped CompactlySupported
namespace MomentRule
open MomentCut
variable {L : (ℝ → ℝ) → ℝ} (h : MomentRule L) {f : ℝ → ℝ}
include h

theorem limit (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z, |f z| ≤ c * SVDBasis.halfWeight z) :
    Tendsto (fun n => L (truncate hf n)) atTop (𝓝 (L f)) := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  have he : Tendsto (fun n : ℕ => Real.exp (-(n:ℝ)/2)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_div] using Real.tendsto_exp_neg_atTop_nhds_zero.comp ht
  have hz := (he.const_mul c).mul_const (L (fun z => Real.exp |z|))
  rw [mul_zero,zero_mul] at hz
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hz
  rw [Real.norm_eq_abs]
  exact h.compare (.of_compact _) (.of_half hf hc hb) (MomentCut.error hf hc hb n)

theorem integral (hf : Continuous f) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ z, |f z| ≤ c * SVDBasis.halfWeight z) :
    ∫ z, f z ∂h.measure = L f := by
  have ht : Tendsto (fun n => ∫ z, truncate hf n z ∂h.measure)
      atTop (𝓝 (∫ z, f z ∂h.measure)) := by
    apply tendsto_integral_of_dominated_convergence (fun z => |f z|)
      (fun n => (truncate hf n).continuous.aestronglyMeasurable)
      (h.integrable (.of_half hf hc hb)).abs
    · exact fun n => Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs]
        exact MomentCut.bound hf n z
    · exact Eventually.of_forall fun z => tendsto_const_nhds.congr'
        ((MomentCut.exact hf z).mono fun _ hn => hn.symm)
  simp_rw [h.compact_integral] at ht
  exact tendsto_nhds_unique ht (h.limit hf hc hb)

theorem half_integral : ∫ z, SVDBasis.halfWeight z ∂h.measure = L SVDBasis.halfWeight :=
  h.integral half_cont (c := 1) zero_le_one fun z => by
    rw [one_mul,abs_of_nonneg (zero_le_one.trans (one_le_half z))]

end MomentRule

end StrongAdditivity.IntegralProbe
