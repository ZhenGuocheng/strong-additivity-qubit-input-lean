import StrongAdditivity.LabelGram
import StrongAdditivity.RepairLift

/-! # Common positive references along each row or column -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {K : I → Matrix B E ℂ} {N Y Z : I → CMatrix A} {M : B → CMatrix A} {x a : ℝ}
variable {m : Matching I}

def reference (m : Matching I) (Y : I → CMatrix A) (i : I) :=
  rowG Y i + rowG Y (m.mate i)

omit [Fintype I] [DecidableEq I] [DecidableEq A] in
theorem reference_positive (h : ∀ i, (rowG Y i).PosDef) (i : I) :
    (reference m Y i).PosDef :=
  (h i).add_posSemidef (h _).posSemidef

omit [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem reference_lift (h : RowSupport m K) (hy : ∀ i, (rowG Y i).PosDef) :
    ∃ M : B → CMatrix A, Respects K (reference m Y) M ∧ ∀ b, (M b).PosDef := by
  classical
  have he (b : B) : ∃ R : CMatrix A, R.PosDef ∧
      ∀ i e, K i b e ≠ 0 → R = reference m Y i := by
    by_cases ht : ∃ i e, K i b e ≠ 0
    · obtain ⟨i,e,hi⟩ := ht
      refine ⟨_,reference_positive (m := m) hy i,?_⟩
      intro j f hj
      rcases h i j b e f hi hj with rfl|rfl
      · rfl
      rw [reference,reference,m.flip,add_comm]
    exact ⟨1,Matrix.PosDef.one,fun i e hi => False.elim (ht ⟨i,e,hi⟩)⟩
  choose M hm hn using he
  exact ⟨M,fun i b e => hn b i e,hm⟩

omit [Fintype I] [DecidableEq I] [DecidableEq A] in
theorem reference_lower (i : I) : rowG Y i ≤ reference m Y i :=
  le_add_of_nonneg_right (rowG_pos _ _)

omit [Fintype I] [DecidableEq I] [DecidableEq A] in
theorem reference_upper (hx : 0 < x) (hx' : x ≤ 1)
    (hc : ∀ i, x • rowG Y (m.mate i) ≤ rowG Y i) (i : I) :
    reference m Y i ≤ (2/x) • rowG Y i := by
  have ht : x • reference m Y i ≤ (2:ℝ) • rowG Y i := by
    rw [reference,smul_add,two_smul]
    exact add_le_add ((smul_le_smul_of_nonneg_right hx' (rowG_pos Y i)).trans_eq
      (one_smul ℝ _)) (hc i)
  have he := smul_le_smul_of_nonneg_left ht (inv_nonneg.mpr hx.le)
  rwa [inv_smul_smul₀ hx.ne',smul_smul,← div_eq_inv_mul] at he

omit [Fintype I] [DecidableEq I] in
theorem reference_log (hy : ∀ i, (rowG Y i).PosDef) (hx : 0 < x) (hx' : x ≤ 1)
    (hc : ∀ i, x • rowG Y (m.mate i) ≤ rowG Y i) (Z : I → CMatrix A) (i : I) :
    HS ((cfc Real.log (reference m Y i) - logLeft (Y i)) * Z i) ≤
      Real.log (2/x) * HS (Z i) := by
  have hb : 1 ≤ 2/x := (le_div_iff₀ hx).mpr (by linarith)
  simpa only [Real.log_one,sub_zero,logLeft,rowG] using
    HS_log_order (hy i) (reference_positive (m := m) hy i) zero_lt_one le_rfl hb
      (by rw [one_smul]; exact reference_lower i) (reference_upper hx hx' hc i) (Z i)

end StrongAdditivity.RelativeLog
