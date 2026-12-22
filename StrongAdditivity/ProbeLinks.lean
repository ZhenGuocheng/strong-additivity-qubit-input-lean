import StrongAdditivity.FastLinks
import StrongAdditivity.DualJump

/-! # Logarithmic transport at the two kinds of vertices -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples.Probe
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} {K : I → Matrix B E ℂ}
    {C : CMatrix I} {w : u.Samples K C} {a : ℝ}
    [Nonempty I] (v : w.Probe) (h : CycleData u K C a) (hu : u.Separated) (ho : w.Optimal)
include h hu ho

theorem row_comm (i : I) :
    w.scale.Fast fun j => HS (commMat
      (logLeft ((w j).Y i) - logLeft ((w j).Y (u.row.mate i))) (v.N j i) * (w j).Y i) := by
  exact fast_link (w := w) (Y := fun j => (w j).Y) (N := v.N) (T := v.T) u.row i
    (fun j => (v.actions j).row i) (fun j k => pd_of_lower (w j).pos ((w j).floor k).1)
    (fun j => (w j).compare.1) v.error (v.row_jump h hu ho i)

theorem col_comm (i : I) :
    w.scale.Fast fun j => HS (commMat
      (logRight ((w j).Y i) - logRight ((w j).Y (u.col.mate i))) (v.W j i) * ((w j).Y i)ᴴ) := by
  have he (j : ℕ) : act (v.W j) (adjBlocks (w j).Y) = adjBlocks (v.T j) :=
    (adj_revAct _ _).symm
  have ha := fast_link (w := w) (Y := fun j => adjBlocks (w j).Y) (N := v.W)
    (T := fun j => adjBlocks (v.D j)) u.col i (fun j => (v.actions j).col i)
    (fun j k => pd_of_lower (w j).pos ((w j).floor.adj k).1)
  have hc (j : ℕ) (k : I) : w.scale.x j • rowG (adjBlocks (w j).Y) (u.col.mate k) ≤
      rowG (adjBlocks (w j).Y) k := by
    simp only [rowG,adjBlocks,conjTranspose_conjTranspose]
    exact (w j).compare.2 k
  have hs : w.scale.Fast fun j => √(tupleMass
      (act (v.W j) (adjBlocks (w j).Y) - adjBlocks (v.D j))) := by
    simp only [he,dual_mass]
    exact v.error
  have hj := v.col_jump h hu ho i
  have hr : w.scale.Fast fun j => HS ((u.sideMap u.col 0 i).jump
      (adjBlocks (w j).Y) (act (v.W j) (adjBlocks (w j).Y)) (adjBlocks (v.D j))) := by
    simp only [he,GainMap.dual_jump]
    exact hj
  simpa only [logRight,logLeft,adjBlocks,conjTranspose_conjTranspose] using ha hc hs hr

end StrongAdditivity.Regulation.Samples.Probe
