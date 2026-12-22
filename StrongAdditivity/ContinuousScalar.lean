import StrongAdditivity.RepairedSequence
import StrongAdditivity.DiagonalGauge
import StrongAdditivity.RepairLimits

/-! # Scalar reduction for the regularized continuous functional -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ}
    [DecidableEq E] [Nonempty I] {Y : w.Tuples}

theorem Repair.le_scalar (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hr : Repair w o c Y) (hc : SingleCycle u.row u.col) :
    c ≤ fixedScore o K C 1 := by
  obtain ⟨N,R,z,hg,he⟩ := diagonal_gauge h ha (hr.maximizing h ha) hc
  obtain ⟨hm,hv⟩ := hr.changed h ha hg
  let W := fun j => diagonalTuple (z j)
  have hs := (mass_convergence (W := W) hm he).const_mul (fixedScore o K C 1)
  rw [mul_one] at hs
  have hl := objective_convergence (W := W) o h ha hm he hv
  exact le_of_tendsto_of_tendsto hl hs
    (Eventually.of_forall fun j => direct_upper o h.regular.orthogonal h.herm (z j))

/-- Equality of the supremum over all block sizes with the scalar maximum. -/
theorem best_eq_fixed (o : Ordering u) (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hc : SingleCycle u.row u.col) :
    bestScore o K C = fixedScore o K C 1 := by
  obtain ⟨_,_,_,hr⟩ := samples_from_maxima o h hc
  exact le_antisymm (hr.le_scalar h ha hc) (scalar_le_best o h.regular.orthogonal h.herm)

end StrongAdditivity.IntegralProbe
