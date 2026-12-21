import StrongAdditivity.BridgeLog
import StrongAdditivity.CentralRoots
import StrongAdditivity.RootWeight

/-! # A local Gram square root commutes rapidly with the log difference on its link -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    [DecidableEq I] [DecidableEq E] [Nonempty I] {a : ℝ}
    (h : CycleData u K C a) (hu : u.Separated)

include h hu

theorem row_central {i : I} {P : w.EndAt i}
    (he : w.scale.Near (P.L * w.block i) (w.rowDiff i * w.block i)) : w.Central i P :=
  fun _ ht => (Wire.mutual_replace he).mpr (ht.row_log h hu i)

theorem col_central {i : I} {P : w.EndAt i}
    (he : w.scale.Near (w.block i * P.R) (w.block i * w.colDiff i)) : w.Central i P :=
  fun _ ht => (Wire.mutual_replace_right he).mpr (ht.col_log h hu i)

variable (hc : SingleCycle u.row u.col) (w : u.Samples K C)
include hc

theorem row_root (i : I) :
    w.scale.Near (rootSeq (w.block i) * w.rowDiff i) (w.rowDiff i * rootSeq (w.block i)) := by
  let k := u.row.mate i
  let f := w.rowBridge i k rfl
  let F := w.frame i
  let G := w.frame k
  let P := f.sourceLog F G
  let Q := f.targetLog F G
  have he : Q.L = seqAdj P.L := f.source_adj_L F G rfl rfl
  have hl : w.scale.Near (P.L * w.block i) (w.rowDiff i * w.block i) :=
    f.source_left F G (w.block_hs i) (w.block_hs k) rfl rfl
  have hr : w.scale.Near (Q.L * w.block i) (w.rowDiff i * w.block i) :=
    f.target_left F G (w.block_hs i) (w.block_hs k) rfl rfl
  have hp := row_central (P := P) h hu hl
  have hq := row_central (P := Q) h hu hr
  have hh := hp.root_left hq h hu hc he
  rw [he] at hr
  exact root_replace (w.rowDiff_adj i) hl hr hh

theorem col_root (i : I) :
    w.scale.Near (rootSeq (seqAdj (w.block i)) * w.colDiff i)
      (w.colDiff i * rootSeq (seqAdj (w.block i))) := by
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
  have hp := col_central (P := P) h hu hl
  have hq := col_central (P := Q) h hu hr
  have hh := hp.root_right hq h hu hc he
  have hl' := hl.adj
  have hr' := hr.adj
  rw [seqAdj_mul,seqAdj_mul,colDiff_adj] at hl' hr'
  rw [he] at hr'
  exact root_replace (w.colDiff_adj i) hl' hr' hh

end StrongAdditivity.Regulation.Samples
