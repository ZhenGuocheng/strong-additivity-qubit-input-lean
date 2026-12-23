import StrongAdditivity.SharedLog

/-! # The column estimate and the relative logarithm on a pair of directions -/

noncomputable section
namespace StrongAdditivity.RelativeLog
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A]
    {K : I → Matrix B E ℂ} {N Y Z : I → CMatrix A} {M : B → CMatrix A} {x a : ℝ}
variable [Nonempty I] {m : Matching I}

theorem col_log (S : GainMap I) (hg : GramControl (adjBlocks S.K) a)
    (ha : 0 < a) (ha' : a ≤ 1) (hy : ∀ i, (colG Y i).PosDef) (hx : 0 < x) (hx' : x ≤ 1)
    (hc : ∀ i, x • colG Y (m.mate i) ≤ colG Y i)
    (hr : RowSupport m (adjBlocks S.K)) (Z : I → CMatrix A) :
    HS (S.rightLog Y Z) ≤ logFactor I (Fintype.card S.E) a x * √(tupleMass Z) := by
  have he (i : I) : rowG (adjBlocks Y) i = colG Y i := by
    rw [rowG,colG,adjBlocks,conjTranspose_conjTranspose]
  have h := row_log (Y := adjBlocks Y) S.adj hg ha ha' (fun i => (he i).symm ▸ hy i) hx hx'
    (fun i => by rw [he,he]; exact hc i) hr (adjBlocks Z)
  rw [S.adj_leftLog,tupleMass_adj] at h
  exact (HS_adj _).symm.trans_le h

theorem log_difference (S : GainMap I) {m' : Matching I}
    (hg : GramControl S.K a) (hg' : GramControl (adjBlocks S.K) a)
    (ha : 0 < a) (ha' : a ≤ 1) {δ : ℝ} (hδ : 0 < δ) (hy : GramFloor δ Y)
    (hx : 0 < x) (hx' : x ≤ 1) (hc : ComparableGrams m.mate m'.mate x Y)
    (hr : RowSupport m S.K) (hr' : RowSupport m' (adjBlocks S.K)) (Z : I → CMatrix A) :
    HS (S.residual Y Z) ≤ (logFactor I (Fintype.card S.B) a x +
      logFactor I (Fintype.card S.E) a x) * √(tupleMass Z) := by
  have hf := ((Matrix.PosDef.one : (1 : CMatrix A).PosDef).smul hδ).isStrictlyPositive
  rw [S.residual_eq,add_mul]
  exact (HS_sub _ _).trans (add_le_add
    (row_log S hg ha ha' (fun i => Matrix.isStrictlyPositive_iff_posDef.mp
      (hf.of_le (hy i).1)) hx hx' hc.1 hr Z)
    (col_log S hg' ha ha' (fun i => Matrix.isStrictlyPositive_iff_posDef.mp
      (hf.of_le (hy i).2)) hx hx' hc.2 hr' Z))

end StrongAdditivity.RelativeLog
