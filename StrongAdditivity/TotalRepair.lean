import StrongAdditivity.RepairTraceNorm

/-! # Total trace of the repair obtained by positive iteration -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    {Y W Z H : I → CMatrix A} {δ t b : ℝ} {u : Regulation I}
variable {X : I → CMatrix A} {U : I → BasisU A}

theorem repair_trace (u : Regulation I) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (hu : ∀ i, inFrame (U i) (X i) = Y i)
    (ht : 0 ≤ t) (ht' : 2*t ≤ 1/2) (hb : 0 ≤ b)
    (hr : ∀ i, excess (X i) (X (u.row.mate i)) t ≤ b) (hc : ∀ i, excess (Y i) (Y (u.col.mate i)) t ≤ b) :
    ∃ Z : I → CMatrix A, (∀ i, 0 ≤ Z i) ∧ (∑ i, (Z i).trace.re) ≤ 4 * Fintype.card I * b ∧
      (∀ i, t • (X (u.row.mate i) + Z (u.row.mate i)) ≤ X i + Z i) ∧
      (∀ i, t • inFrame (U (u.col.mate i)) (X (u.col.mate i) + Z (u.col.mate i)) ≤ inFrame (U i) (X i + Z i)) := by
  let R := fun i => (t • X (u.row.mate i) - X i)⁺
  let C := fun i => (t • Y (u.col.mate i) - Y i)⁺
  let H := fun i => R i + outFrame (U i) (C i)
  have hR (i) : 0 ≤ R i := CFC.posPart_nonneg _
  have hC (i) : 0 ≤ C i := CFC.posPart_nonneg _
  have hH (i) : 0 ≤ H i ∧ (H i).trace.re ≤ 2*b := by
    refine ⟨add_nonneg (hR i) (outFrame_nonneg _ (hC i)),?_⟩
    unfold H
    rw [Matrix.trace_add, Complex.add_re, outFrame_trace,two_mul]
    exact add_le_add (hr i) (hc i)
  obtain ⟨Z,hZ,h⟩ := repair_fixed u.row.mate u.col.mate U H ht ht' (by positivity : 0 ≤ 2*b) hH
  have h₁ (i) : R i + t • Z (u.row.mate i) ≤ Z i := by
    apply le_trans _ (h i).symm.le
    apply add_le_add (le_add_of_nonneg_right (outFrame_nonneg _ (hC i)))
    exact smul_le_smul_of_nonneg_left
      (le_add_of_nonneg_right (outFrame_nonneg _ (inFrame_nonneg _ (hZ _).1))) ht
  have h₂ (i) : C i + t • inFrame (U (u.col.mate i)) (Z (u.col.mate i)) ≤ inFrame (U i) (Z i) := by
    have h₃ : outFrame (U i) (C i) +
        t • outFrame (U i) (inFrame (U (u.col.mate i)) (Z (u.col.mate i))) ≤ Z i := by
      apply le_trans _ (h i).symm.le
      exact add_le_add (le_add_of_nonneg_left (hR i)) (smul_le_smul_of_nonneg_left
        (le_add_of_nonneg_left (hZ _).1) ht)
    simpa only [inFrame_add, inFrame_smul, in_out_frame] using inFrame_mono (U i) h₃
  have hn : (∑ i, (Z i).trace.re) ≤ 4 * Fintype.card I * b := by
    calc
      _ = totalNorm Z := Finset.sum_congr rfl fun i _ =>
        (traceNorm_posSemidef_eq_trace_re _ (nonneg_iff_posSemidef.mp (hZ i).1)).symm
      _ ≤ 2 * totalNorm H := fixed_total u U ht ht' h
      _ ≤ 2 * ∑ _i : I, 2*b := by
        apply mul_le_mul_of_nonneg_left _ zero_le_two
        refine Finset.sum_le_sum fun i _ => ?_
        rw [traceNorm_posSemidef_eq_trace_re _ (nonneg_iff_posSemidef.mp (hH i).1)]
        exact (hH i).2
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  refine ⟨Z,fun i => (hZ i).1,hn,?_,?_⟩
  · intro i
    rw [smul_add]
    apply le_trans (add_le_add (add_positive_part (hx i) (hx (u.row.mate i)) ht) le_rfl)
    rw [add_assoc]
    exact add_le_add le_rfl (h₁ i)
  · intro i
    rw [inFrame_add,inFrame_add,hu,hu,smul_add]
    apply le_trans (add_le_add (add_positive_part (hy i) (hy (u.col.mate i)) ht) le_rfl)
    rw [add_assoc]
    exact add_le_add le_rfl (h₂ i)

end StrongAdditivity.IntegralProbe
