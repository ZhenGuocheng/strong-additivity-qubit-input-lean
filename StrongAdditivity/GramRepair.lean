import StrongAdditivity.RepairFixedPoint
import StrongAdditivity.TraceTail

/-! # Repairing all row and column comparisons at once -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I A : Type} [Fintype I] [Fintype A] [DecidableEq A]
    {X Y : I → CMatrix A} {U : I → BasisU A} {r c : I → I} {t b : ℝ}

theorem add_positive_part {D E : CMatrix A} (hd : 0 ≤ D) (he : 0 ≤ E) (ht : 0 ≤ t) :
    t • E ≤ D + (t • E - D)⁺ := by
  have hh := (nonneg_iff_posSemidef.mp (smul_nonneg ht he)).isHermitian.sub
    (nonneg_iff_posSemidef.mp hd).isHermitian
  exact sub_le_iff_le_add'.mp (self_le_positive hh)

theorem gram_repair (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (hu : ∀ i, inFrame (U i) (X i) = Y i)
    (ht : 0 ≤ t) (ht' : 2*t ≤ 1/2) (hb : 0 ≤ b)
    (hr : ∀ i, excess (X i) (X (r i)) t ≤ b) (hc : ∀ i, excess (Y i) (Y (c i)) t ≤ b) :
    ∃ Z : I → CMatrix A, (∀ i, 0 ≤ Z i ∧ (Z i).trace.re ≤ 4*b) ∧
      (∀ i, t • (X (r i) + Z (r i)) ≤ X i + Z i) ∧
      (∀ i, t • inFrame (U (c i)) (X (c i) + Z (c i)) ≤ inFrame (U i) (X i + Z i)) := by
  let R := fun i => (t • X (r i) - X i)⁺
  let C := fun i => (t • Y (c i) - Y i)⁺
  let H := fun i => R i + outFrame (U i) (C i)
  have hR (i) : 0 ≤ R i := CFC.posPart_nonneg _
  have hC (i) : 0 ≤ C i := CFC.posPart_nonneg _
  have hH (i) : 0 ≤ H i ∧ (H i).trace.re ≤ 2*b := by
    refine ⟨add_nonneg (hR i) (outFrame_nonneg _ (hC i)),?_⟩
    unfold H
    rw [Matrix.trace_add, Complex.add_re, outFrame_trace,two_mul]
    exact add_le_add (hr i) (hc i)
  obtain ⟨Z,hZ,h⟩ := repair_fixed r c U H ht ht' (by positivity : 0 ≤ 2*b) hH
  have h₁ (i) : R i + t • Z (r i) ≤ Z i := by
    apply le_trans _ (h i).symm.le
    apply add_le_add (le_add_of_nonneg_right (outFrame_nonneg _ (hC i)))
    exact smul_le_smul_of_nonneg_left
      (le_add_of_nonneg_right (outFrame_nonneg _ (inFrame_nonneg _ (hZ _).1))) ht
  have h₂ (i) : C i + t • inFrame (U (c i)) (Z (c i)) ≤ inFrame (U i) (Z i) := by
    have h₃ : outFrame (U i) (C i) +
        t • outFrame (U i) (inFrame (U (c i)) (Z (c i))) ≤ Z i := by
      apply le_trans _ (h i).symm.le
      exact add_le_add (le_add_of_nonneg_left (hR i)) (smul_le_smul_of_nonneg_left
        (le_add_of_nonneg_left (hZ _).1) ht)
    simpa only [inFrame_add, inFrame_smul, in_out_frame] using inFrame_mono (U i) h₃
  refine ⟨Z,fun i => ⟨(hZ i).1,(hZ i).2.trans_eq (by ring)⟩,?_,?_⟩
  · intro i
    rw [smul_add]
    apply le_trans (add_le_add (add_positive_part (hx i) (hx (r i)) ht) le_rfl)
    rw [add_assoc]
    exact add_le_add le_rfl (h₁ i)
  · intro i
    rw [inFrame_add,inFrame_add,hu,hu,smul_add]
    apply le_trans (add_le_add (add_positive_part (hy i) (hy (c i)) ht) le_rfl)
    rw [add_assoc]
    exact add_le_add le_rfl (h₂ i)

end StrongAdditivity
