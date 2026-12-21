import StrongAdditivity.LocalRoot
import StrongAdditivity.ExponentialStep

/-! # Row and column logarithmic links of the two cycle problems -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    [DecidableEq I] [DecidableEq E] [Nonempty I]
open scoped ComplexOrder MatrixOrder

structure Hypotheses (w : u.Samples K C) : Prop where
  data : ∃ a : ℝ, CycleData u K C a
  gap : u.Separated
  orbit : SingleCycle u.row u.col

namespace Hypotheses
variable (h : w.Hypotheses)
include h

theorem row_link (i : I) :
    LogLink w.scale (w.block i) (w.block (u.row.mate i)) (w.rowDiff i) := by
  obtain ⟨a,ha⟩ := h.data
  refine ⟨rfl,fun j => pd_of_lower (w j).pos ((w j).floor i).1,
    fun j => pd_of_lower (w j).pos ((w j).floor (u.row.mate i)).1,fun j => ?_,
    fun j => (w j).compare.1 i,row_root ha h.gap h.orbit w i⟩
  have he := (w j).compare.1 (u.row.mate i)
  rw [u.row.flip] at he
  exact he

theorem col_link (i : I) :
    LogLink w.scale (seqAdj (w.block i)) (seqAdj (w.block (u.col.mate i))) (w.colDiff i) := by
  obtain ⟨a,ha⟩ := h.data
  have hh (j k) : seqAdj (w.block k) j * (seqAdj (w.block k) j)ᴴ = colG (w j).Y k := by
    simp only [seqAdj,block,colG,Matrix.conjTranspose_conjTranspose]
  refine ⟨?_,fun j => ?_,fun j => ?_,fun j => ?_,fun j => ?_,col_root ha h.gap h.orbit w i⟩
  · funext j
    simp only [colDiff,Pi.sub_apply,colLog,seqLogL,logLeft,logRight,seqAdj,block,
      Matrix.conjTranspose_conjTranspose]
  · rw [hh]; exact pd_of_lower (w j).pos ((w j).floor i).2
  · rw [hh]; exact pd_of_lower (w j).pos ((w j).floor (u.col.mate i)).2
  · rw [hh,hh]
    have he := (w j).compare.2 (u.col.mate i)
    rw [u.col.flip] at he
    exact he
  · rw [hh,hh]; exact (w j).compare.2 i

end Hypotheses
end StrongAdditivity.Regulation.Samples
