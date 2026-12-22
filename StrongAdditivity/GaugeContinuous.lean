import StrongAdditivity.ScoreGauge
import StrongAdditivity.SpreadObjective

/-! # The continuous objective in matched square coordinates -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {o : Ordering u}
    {a c : ℝ}

theorem gauge_objective [Nonempty I] {N R : I → CMatrix A} (hg : Gauge u N R)
    (h : CycleData u K C a) (o : Ordering u) (Y : I → CMatrix A) :
    objective o K C (changeBlocks N R Y) = objective o K C Y := by
  let L : I → ReferenceIsometry A A := fun i => ⟨_,hg.left i⟩
  let W : I → ReferenceIsometry A A := fun i => ⟨_,hg.right i⟩
  have agree {X Z : ReferenceIsometry A A} (hx : X.matrix = Z.matrix) : X = Z := by
    cases X; cases Z; simp_all
  have he : Aligned u L W := by
    constructor
    · intro i
      exact agree (hg.row i)
    · intro i
      exact agree (hg.col i)
  exact he.objective_eq h o Y

end StrongAdditivity.IntegralProbe
