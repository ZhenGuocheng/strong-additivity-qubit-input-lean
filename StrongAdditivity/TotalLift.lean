import StrongAdditivity.TotalRepair
import StrongAdditivity.PeakRepair

/-! # Reconstructing comparable invertible blocks with rapid Hilbert–Schmidt displacement -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    {Y W Z H : I → CMatrix A} {δ t b : ℝ} {u : Regulation I}

theorem lift_total (u : Regulation I) (ht : 0 ≤ t) (ht' : 2*t ≤ 1/2) (hb : 0 ≤ b)
    (hy : GramFloor δ Y)
    (hr : ∀ i, excess (rowG Y i) (rowG Y (u.row.mate i)) t ≤ b)
    (hc : ∀ i, excess (colG Y i) (colG Y (u.col.mate i)) t ≤ b) :
    ∃ W : I → CMatrix A, GramFloor δ W ∧ ComparableGrams u.row.mate u.col.mate t W ∧
      tupleMass (W-Y) ≤ 4 * Fintype.card I * b ∧
      tupleMass Y ≤ tupleMass W ∧ tupleMass W ≤ tupleMass Y + 4 * Fintype.card I * b := by
  obtain ⟨U,he,hu⟩ := polar_tuple Y
  obtain ⟨Z,hz,hn,h₁,h₂⟩ := repair_trace u (rowG_pos Y) (colG_pos Y) hu ht ht' hb hr hc
  let W := fun i => polarLift (rowG Y i + Z i) (U i)
  have hl (i) : rowG W i = rowG Y i + Z i :=
    polarLift_left (add_nonneg (rowG_pos Y i) (hz i)) (U i)
  have hk (i) : colG W i = inFrame (U i) (rowG Y i + Z i) :=
    polarLift_right (add_nonneg (rowG_pos Y i) (hz i)) (U i)
  have hm (i) : rowG Y i ≤ rowG W i ∧ colG Y i ≤ colG W i := by
    rw [hl,hk,← hu]
    exact ⟨le_add_of_nonneg_right (hz i), inFrame_mono _ (le_add_of_nonneg_right (hz i))⟩
  refine ⟨W,fun i => ⟨(hy i).1.trans (hm i).1,(hy i).2.trans (hm i).2⟩,⟨?_,?_⟩,?_,?_,?_⟩
  · intro i
    rw [hl,hl]
    exact h₁ i
  · intro i
    rw [hk,hk]
    exact h₂ i
  · rw [mass_gram]
    refine (Finset.sum_le_sum fun i _ => ?_).trans hn
    have h := polarLift_cost (rowG_pos Y i) (hz i) (U i)
    rwa [← he i] at h
  · rw [mass_gram,mass_gram]
    exact Finset.sum_le_sum fun i _ => trace_mono_re (hm i).1
  · rw [mass_gram,mass_gram]
    apply le_trans _ (add_le_add le_rfl hn)
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change (rowG W i).trace.re ≤ (rowG Y i).trace.re + _
    rw [hl,Matrix.trace_add,Complex.add_re]

end StrongAdditivity.IntegralProbe
