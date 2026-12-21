import StrongAdditivity.SampleBridge

/-! # Compatibility of a family of endomorphisms at the link vertices -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} (w : u.Samples K C)

abbrev EndAt (w : u.Samples K C) (i : I) := Wire w.scale (w.block i) (w.block i)
abbrev Family (w : u.Samples K C) := ∀ i, w.EndAt i

structure Compatible (P : w.Family) : Prop where
  row : ∀ i, w.scale.Near ((P i).L * w.block i) ((P (u.row.mate i)).L * w.block i)
  col : ∀ i, w.scale.Near (w.block i * (P i).R) (w.block i * (P (u.col.mate i)).R)

variable {w} {i k : I} {P : w.Family}

theorem row_push_iff (h : u.row.mate i = k) (X : w.EndAt i) (Y : w.EndAt k) :
    ((w.rowBridge i k h).push X).Same Y ↔
      w.scale.Near (X.L * w.block k) (Y.L * w.block k) := by
  rw [Wire.Same,Bridge.push_L _ _ rfl]

theorem col_push_iff (h : u.col.mate i = k) (X : w.EndAt i) (Y : w.EndAt k) :
    ((w.colBridge i k h).push X).Same Y ↔
      w.scale.Near (w.block k * X.R) (w.block k * Y.R) := by
  rw [Wire.same_iff,Bridge.push_R _ _ rfl]

theorem Compatible.row_push (hc : w.Compatible P) (h : u.row.mate i = k) :
    ((w.rowBridge i k h).push (P i)).Same (P k) := by
  rw [row_push_iff]
  have he := (hc.row k).symm
  rwa [(u.row.mate_eq).mpr h.symm] at he

theorem Compatible.col_push (hc : w.Compatible P) (h : u.col.mate i = k) :
    ((w.colBridge i k h).push (P i)).Same (P k) := by
  rw [col_push_iff]
  have he := (hc.col k).symm
  rwa [(u.col.mate_eq).mpr h.symm] at he

theorem compatible_of_push
    (hr : ∀ i k (h : u.row.mate i = k), ((w.rowBridge i k h).push (P i)).Same (P k))
    (hc : ∀ i k (h : u.col.mate i = k), ((w.colBridge i k h).push (P i)).Same (P k)) :
    w.Compatible P where
  row i := ((row_push_iff (u.row.flip i) _ _).mp (hr _ _ (u.row.flip i))).symm
  col i := ((col_push_iff (u.col.flip i) _ _).mp (hc _ _ (u.col.flip i))).symm

end StrongAdditivity.Regulation.Samples
