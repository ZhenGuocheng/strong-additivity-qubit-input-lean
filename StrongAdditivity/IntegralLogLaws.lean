import StrongAdditivity.IntegralLinks
import StrongAdditivity.FamilyLinks

/-! # Weighted logarithmic commutators for the double-integral problem -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ}
    [DecidableEq E] [Nonempty I]
    (h : CycleData u K C a) (ha : a ≤ 1/2) (hm : Maximizing w o c)

include h ha hm

theorem Maximizing.logs : w.LogLaws where
  row := by
    intro P hp i
    obtain ⟨v,hv,_⟩ := hp.probe i
    obtain ⟨s⟩ := tests_exist v h ha hm
    have hc := s.row_comm i
    simp only [hv] at hc
    rw [DecayScale.Near,← sub_mul]
    exact hc
  col := by
    intro P hp i
    obtain ⟨v,_,hv,_⟩ := hp.probe i
    obtain ⟨s⟩ := tests_exist v h ha hm
    have hc := s.col_comm i
    simp only [hv] at hc
    have he : w.scale.Near (w.colDiff i * seqAdj (P i).R * seqAdj (w.block i))
        (seqAdj (P i).R * w.colDiff i * seqAdj (w.block i)) := by
      rw [DecayScale.Near,← sub_mul]
      exact hc
    have hd := he.adj.symm
    simp only [seqAdj_mul,seqAdj_adj,colDiff_adj] at hd
    exact hd

end StrongAdditivity.IntegralProbe
