import StrongAdditivity.DiagonalEdges
import StrongAdditivity.CutCycle
import StrongAdditivity.GaugeFrame
import StrongAdditivity.Diagonal

/-! # A common diagonal approximation up to matched changes of coordinates -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable [DecidableEq I] [Nonempty I] [DecidableEq E] {o : Ordering u}
open Topology

theorem diagonal_gauge (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col) :
    ∃ (N R : w.Tuples) (z : (j : ℕ) → w.Sizes j → I → ℂ),
      (∀ j, Gauge u (N j) (R j)) ∧
      Tendsto (fun j => tupleMass (diagonalTuple (z j) -
        changeBlocks (N j) (R j) (w j).Y)) atTop (𝓝 0) := by
  obtain ⟨T⟩ := cut_tree w hc (Classical.arbitrary I)
  obtain ⟨Q,X,hx,hd⟩ := T.diagonal_edges h ha hm hc
  choose y hy using hd
  let z := fun j (l : w.Sizes j) i => y i j l
  let N := coordinate T.L Q
  let R := coordinate T.R Q
  refine ⟨N,R,z,coordinate_gauge T.unit T.R_unit T.rows T.cols Q,?_⟩
  have hi (i : I) : VanishingHS (fun j => diagonalTuple (z j) i)
      (fun j => changeBlocks (N j) (R j) (w j).Y i) := by
    change VanishingHS (fun j => diagonal (y i j))
      (fun j => changeBlocks (coordinate T.L Q j) (coordinate T.R Q j) (fun k => w.block k j) i)
    rw [coordinate_value]
    have hg : seqConj (seqAdj (basisSeq Q)) (X i) = fun j => diagonal (y i j) := by
      rw [seqConj,seqAdj_adj]
      exact funext (hy i)
    rw [← hg]
    exact (hx i).symm.frame (basisSeq_unit Q)
  unfold VanishingHS at hi
  simpa only [tupleMass_eq,Pi.sub_apply,zero_pow (by decide : (2:ℕ) ≠ 0),Finset.sum_const_zero]
    using tendsto_finsetSum Finset.univ (fun i _ => (hi i).pow 2)

end StrongAdditivity.Regulation.Samples
