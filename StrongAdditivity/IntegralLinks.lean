import StrongAdditivity.PenaltyDecay

/-! # Recovering both logarithmic differences from the continuous penalty -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ}
    [DecidableEq E] {v : w.Probe} {h : CycleData u K C a} (s : Tests v o h)

include s

theorem Tests.row_comm (i : I) :
    w.scale.Fast fun j => HS (commMat
      (logLeft ((w j).Y i) - logLeft ((w j).Y (u.row.mate i))) (v.N j i) * (w j).Y i) := by
  apply s.extract_fast (penaltyMap u.row i) true (joint_penalty _ _)
    (fun t => (pair u B E i h.regular.pos h.small t.property.1 t.property.2).1)
    (fun _ _ hp => hp.row i)
  intro j t ht
  have hg : w.scale.x j • rowG (w j).Y i ≤ rowG (w j).Y (u.row.mate i) := by
    have he := (w j).compare.1 (u.row.mate i)
    rw [u.row.flip] at he
    exact he
  rw [HS_sq]
  exact weighted_sq (u.row.ne i).symm ((v.actions j).row i) t.property.1 t.property.2
    ht (w.scale.pos j) hg

theorem Tests.col_comm (i : I) :
    w.scale.Fast fun j => HS (commMat
      (logRight ((w j).Y i) - logRight ((w j).Y (u.col.mate i))) (v.W j i) * ((w j).Y i)ᴴ) := by
  apply s.extract_fast (penaltyAdj u.col i) false (joint_adj _ _)
    (fun t => (pair u B E i h.regular.pos h.small t.property.1 t.property.2).2)
    (fun _ _ hp => hp.col i)
  intro j t ht
  have hg : w.scale.x j • rowG (adjBlocks (w j).Y) i ≤
      rowG (adjBlocks (w j).Y) (u.col.mate i) := by
    have he := (w j).compare.2 (u.col.mate i)
    rw [u.col.flip] at he
    simp only [rowG,adjBlocks,conjTranspose_conjTranspose]
    exact he
  have he : act (v.W j) (adjBlocks (w j).Y) = adjBlocks (v.T j) := (adj_revAct _ _).symm
  have hd := congrArg (fun x : ℝ => x^2) (dual (penaltyMap u.col i t) (w j).Y (v.T j))
  simp only [HS_sq] at hd
  have hc := weighted_sq (u.col.ne i).symm ((v.actions j).col i) t.property.1 t.property.2
    ht (w.scale.pos j) hg
  rw [he] at hc
  rw [HS_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd.le (sq_nonneg (2*√((w.scale.x j)⁻¹)+1)))
  simp only [logRight,logLeft,adjBlocks,conjTranspose_conjTranspose] at hc ⊢
  exact hc

end StrongAdditivity.IntegralProbe
