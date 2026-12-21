import StrongAdditivity.PairedTransport
import StrongAdditivity.PolarAction

/-! # Central pairs for the logarithms of row and column links -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    [DecidableEq I] [DecidableEq E] [Nonempty I] (h : w.Hypotheses)

def colLeft (w : u.Samples K C) (i : I) := seqConj (polarSeq (w.block i)) (w.colDiff i)

include h

theorem Hypotheses.row_pair (i : I) : w.Paired i (w.rowDiff i) := by
  obtain ⟨a,ha⟩ := h.data
  let k := u.row.mate i
  let f := w.rowBridge i k rfl
  let F := w.frame i
  let G := w.frame k
  let P := f.sourceLog F G
  let Q := f.targetLog F G
  have hl : w.scale.Near (P.L * w.block i) (w.rowDiff i * w.block i) :=
    f.source_left F G (w.block_hs i) (w.block_hs k) rfl rfl
  have hr : w.scale.Near (Q.L * w.block i) (w.rowDiff i * w.block i) :=
    f.target_left F G (w.block_hs i) (w.block_hs k) rfl rfl
  exact ⟨(h.row_link i).log_bound.poly,P,Q,row_central ha h.gap hl,row_central ha h.gap hr,
    f.source_adj_L F G rfl rfl,hl,by rwa [rowDiff_adj]⟩

theorem Hypotheses.col_bound (i : I) : LogBound w.scale (w.colLeft i) :=
  (h.col_link i).log_bound.conj (polar_unit _)

theorem Hypotheses.col_pair (i : I) : w.Paired i (w.colLeft i) := by
  obtain ⟨a,ha⟩ := h.data
  let k := u.col.mate i
  let f := w.colBridge i k rfl
  let F := w.frame i
  let G := w.frame k
  let P := f.sourceLog F G
  let Q := f.targetLog F G
  have he : Q.R = seqAdj P.R := f.source_adj_R F G rfl rfl
  have hl : w.scale.Near (w.block i * P.R) (w.block i * w.colDiff i) :=
    f.source_right F G (w.block_hs i) (w.block_hs k) rfl rfl
  have hr : w.scale.Near (w.block i * Q.R) (w.block i * w.colDiff i) :=
    f.target_right F G (w.block_hs i) (w.block_hs k) rfl rfl
  have hp := col_central (P := P) ha h.gap hl
  have hq := col_central (P := Q) ha h.gap hr
  have hs := (h.col_link i).smooth
  have hd := w.colDiff_adj i
  refine ⟨(h.col_bound i).poly,P.polar,Q.polar,
    hp.of_same (P.polar_same hd hl hs),hq.of_same (Q.polar_same hd hr hs),
    Wire.polar_adj he,P.polar_near hd hl,?_⟩
  rw [(h.col_bound i).self]
  exact Q.polar_near hd hr

end StrongAdditivity.Regulation.Samples
