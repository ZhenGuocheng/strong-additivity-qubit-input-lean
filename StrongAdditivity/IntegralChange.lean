import StrongAdditivity.AverageChange
import StrongAdditivity.AverageBounds

/-! # Displacement estimate for the entire truncated objective -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Set
variable {I A B E : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} (o : Ordering u) {K : I → Matrix B E ℂ} {C : CMatrix I} {a p : ℝ}
    (h : CycleData u K C a) (ha : a ≤ 1/2) {Y W : I → CMatrix A}

include ha in
theorem average_change [Nonempty I] (hp : 0 < p) (hp' : p ≤ 1)
    (hy : 0 < tupleMass Y) (hm : tupleMass Y ≤ 2) (hw : tupleMass (W-Y) ≤ 1) :
    Change (average o h.regular.orthogonal p) Y W (8 * variationFactor I B * √(tupleMass (W-Y))) := by
  have hd : ∀ᵐ t ∂volume.restrict (Ioc (cutoff p) 1), 0 ≤ density t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (density_pos ((cutoff_pos hp).trans ht.1)).le
  have hl : ∀ᵐ z ∂parameterMeasure, 0 ≤ probeDensity z :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hb {S : GainMap I} {b : Bool} (hs : Admissible u B E a S b) :
      Change (fun f => f S) Y W (8 * variationFactor I B * √(tupleMass (W-Y))) :=
    Change.point hs.factor hy hm hw
  apply Change.add (hb (full h))
  refine Change.smul (Change.add ?_ (Change.smul ?_ (by norm_num : (0:ℝ) ≤ 4))) u.pos.le
  · unfold penaltyAverage
    apply Change.add
    · exact Change.sum Finset.univ (fun i => ordered p (penaltyMap u.row i)) fun i =>
        Change.integral (joint_penalty _ _) (density_integrable hp hp') continuous_clip hd
          fun t => hb (pair u B E i h.regular.pos h.small t.property.1 t.property.2).1
    · exact Change.sum Finset.univ (fun i => ordered p (penaltyAdj u.col i)) fun i =>
        Change.integral (joint_adj _ _) (density_integrable hp hp') continuous_clip hd
          fun t => hb (pair u B E i h.regular.pos h.small t.property.1 t.property.2).2
  · unfold probeSum
    apply Change.add
    · exact Change.sum o.rows (fun i => probeAverage (horizontal u i)) fun i =>
        Change.integral (joint_row _) probe_integrable continuous_coordinates hl
          fun z => hb (row_ok u B E i h.regular.pos ha z)
    · exact Change.sum o.cols (fun i => probeAverage (vertical u i)) fun i =>
        Change.integral (joint_col _) probe_integrable continuous_coordinates hl
          fun z => hb (col_ok u B E i h.regular.pos ha z)

omit [DecidableEq A] in
theorem adjusted_change (c : ℝ) (hp : 0 < p) (hc : C.IsHermitian)
    (hm : tupleMass Y ≤ 2) (hw : tupleMass (W-Y) ≤ 1) :
    |(blockCost (adjustedCost o C c p) W).re - (blockCost (adjustedCost o C c p) Y).re| ≤
      chargeBound o C c * 5 * √(tupleMass (W-Y)) := by
  have ht := cost_change (adjusted_hermitian o c hc p) Y (W-Y)
  rw [add_sub_cancel] at ht
  have h₁ : √(tupleMass Y) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have h₂ : √(tupleMass (W-Y)) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  have he := cost_bound o c C hp
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul he (by linarith) (by positivity) ((costSize_nonneg _).trans he)) (Real.sqrt_nonneg _))

end StrongAdditivity.IntegralProbe
