import StrongAdditivity.FamilyProbe
import StrongAdditivity.ProbeLinks

/-! # Logarithmic commutators for arbitrary compatible families -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}

def rowLog (w : u.Samples K C) (i : I) : SeqMat w.Sizes := fun j => logLeft ((w j).Y i)
def colLog (w : u.Samples K C) (i : I) : SeqMat w.Sizes := fun j => logRight ((w j).Y i)

def rowDiff (w : u.Samples K C) (i : I) := w.rowLog i - w.rowLog (u.row.mate i)
def colDiff (w : u.Samples K C) (i : I) := w.colLog i - w.colLog (u.col.mate i)

theorem rowLog_adj (w : u.Samples K C) (i : I) : seqAdj (w.rowLog i) = w.rowLog i :=
  funext fun j => (logLeft_herm ((w j).Y i)).eq

theorem colLog_adj (w : u.Samples K C) (i : I) : seqAdj (w.colLog i) = w.colLog i :=
  funext fun j => (logRight_herm ((w j).Y i)).eq

theorem rowDiff_adj (w : u.Samples K C) (i : I) : seqAdj (w.rowDiff i) = w.rowDiff i := by
  rw [rowDiff,seqAdj_sub,rowLog_adj,rowLog_adj]

theorem colDiff_adj (w : u.Samples K C) (i : I) : seqAdj (w.colDiff i) = w.colDiff i := by
  rw [colDiff,seqAdj_sub,colLog_adj,colLog_adj]

/-- The two weighted logarithmic commutators used in the cycle argument. -/
structure LogLaws (w : u.Samples K C) [Nonempty I] [DecidableEq I] [DecidableEq E] : Prop where
  row : ∀ {P : w.Family}, w.Compatible P → ∀ i,
    w.scale.Near (w.rowDiff i * (P i).L * w.block i) ((P i).L * w.rowDiff i * w.block i)
  col : ∀ {P : w.Family}, w.Compatible P → ∀ i,
    w.scale.Near (w.block i * (w.colDiff i * (P i).R)) (w.block i * ((P i).R * w.colDiff i))

variable [Nonempty I] [DecidableEq I] [DecidableEq E] {a : ℝ} {P : w.Family}
    (hp : w.Compatible P) (h : CycleData u K C a) (hu : u.Separated) (ho : w.Optimal)
include hp h hu ho

theorem Compatible.row_log (i : I) :
    w.scale.Near (w.rowDiff i * (P i).L * w.block i) ((P i).L * w.rowDiff i * w.block i) := by
  obtain ⟨v,hv,_⟩ := hp.probe i
  have hc := v.row_comm h hu ho i
  simp only [hv] at hc
  rw [DecayScale.Near,← sub_mul]
  exact hc

theorem Compatible.col_log (i : I) :
    w.scale.Near (w.block i * (w.colDiff i * (P i).R)) (w.block i * ((P i).R * w.colDiff i)) := by
  obtain ⟨v,_,hv,_⟩ := hp.probe i
  have hc := v.col_comm h hu ho i
  simp only [hv] at hc
  have he : w.scale.Near (w.colDiff i * seqAdj (P i).R * seqAdj (w.block i))
      (seqAdj (P i).R * w.colDiff i * seqAdj (w.block i)) := by
    rw [DecayScale.Near,← sub_mul]
    exact hc
  have hd := he.adj.symm
  simp only [seqAdj_mul,seqAdj_adj,colDiff_adj] at hd
  exact hd

omit hp in
theorem Optimal.log_laws : w.LogLaws where
  row hp i := hp.row_log h hu ho i
  col hp i := hp.col_log h hu ho i

end StrongAdditivity.Regulation.Samples
