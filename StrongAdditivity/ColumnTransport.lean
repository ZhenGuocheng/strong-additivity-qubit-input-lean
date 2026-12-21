import StrongAdditivity.ColumnStep
import StrongAdditivity.PolarBridge

/-! # Unitary transport of every compatible family -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    [DecidableEq I] [DecidableEq E] [Nonempty I]
    {i k : I} {P : w.Family}

theorem Compatible.unit_col (hp : w.Compatible P) (h : w.Hypotheses) (hk : u.col.mate i = k) :
    ((w.colUnit i k hk).push (P i)).Same (P k) := by
  rw [Bridge.push_iff,Wire.Same]
  change w.scale.Near ((w.colUnit i k hk).toWire.L * (P i).L * w.block i)
    ((P k).L * (w.colUnit i k hk).toWire.L * w.block i)
  let V := polarSeq (w.block k) * seqAdj (polarSeq (w.block i))
  let E' := expStep (w.colDiff i)
  have hv : w.scale.Poly V := ((polar_unit _).mul (polar_unit _).adj).poly _
  have hs : w.scale.Near (V * w.block i) (w.block k * E') := h.col_rel hk
  have ht := hp.col i
  rw [hk] at ht
  have he : w.scale.Near (w.block k * E' * (P k).R) ((P k).L * (w.block k * E')) := by
    rw [mul_assoc,← mul_assoc (P k).L,(P k).map,mul_assoc]
    exact hp.exp_col h hk
  rw [colUnit_L,mul_assoc,mul_assoc (P k).L,(P i).map]
  refine (ht.left hv).trans ?_
  rw [← mul_assoc]
  exact (hs.right (P k).right).trans (he.trans (hs.symm.left (P k).left))

end StrongAdditivity.Regulation.Samples
