import StrongAdditivity.ResidualProbes
import StrongAdditivity.SmoothProbeBound
import StrongAdditivity.TestIntegralBound
import StrongAdditivity.FixedActions

/-! # Lemma S4 for the original row and column actions -/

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
    (h : CycleData u K C a) (ha : a ≤ 1/2) (hm : Maximizing w o c) {N W : w.Operators}

include h ha hm

/-- Each integral exists at every finite stage. Both errors vanish faster than any power. -/
theorem Maximizing.probe (hl : w.LinkActions N W) (i : I) :
    (∀ j, FiniteIntegral (rowSquare (w j).Y (fun l => N l j) i (u.row.mate i)) ∧
      FiniteIntegral (colSquare (w j).Y (fun l => N l j) i (u.col.mate i))) ∧
    (i ∈ o.rows → w.scale.Fast fun j =>
      iterated (rowSquare (w j).Y (fun l => N l j) i (u.row.mate i))) ∧
    (i ∈ o.cols → w.scale.Fast fun j =>
      iterated (colSquare (w j).Y (fun l => N l j) i (u.col.mate i))) := by
  obtain ⟨v,hv⟩ := prescribed hl i
  have he (j) : (fun l => N l j) = v.N j := (funext (hv j)).symm
  simp only [he]
  exact ⟨fun j => ⟨finite_row v j h.regular.pos ha i,finite_col v j h.regular.pos ha i⟩,
    residual_probes v h ha hm i⟩

end StrongAdditivity.IntegralProbe
