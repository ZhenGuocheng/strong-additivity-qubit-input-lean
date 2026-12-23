import StrongAdditivity.RepairGap

/-! # A cutoff covering the loss of optimality and the intertwining error -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ}

/-- A family of truncated variational problems, including the quadratic normalization. -/
structure SmoothTruncations (d : Level w.scale) (F : ℕ → Average I) (M : ℕ → CMatrix I) : Prop where
  exact : ∀ j, Exact (F j)
  dominated : ∀ j, Dominated (F j) (M j)
  herm : ∀ j, (M j).IsHermitian
  linked : ∀ j, LinkedCost u.row u.col (M j)
  size : w.scale.Moderate fun j => costSize (M j)
  weight : w.scale.Moderate fun j => d.rate j ^ 2 * mass (F j)
  gap : ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ j in atTop,
    (blockCost (M j) (w j).Y).re - value (F j) (w j).Y ≤ b * d.rate j ^ 112

variable [DecidableEq E] [Nonempty I]

theorem smooth_truncations (h : CycleData u K C a) (ha : a ≤ 1/2) (hm : Maximizing w o c)
    {v : w.Probe} {Y : w.Tuples} (d : Level w.scale) (hg : CutData v Y o c d) :
    SmoothTruncations d (fun j => smoothed o h.regular.orthogonal (d.rate j))
      (fun j => adjustedCost o C c (d.rate j)) := by
  refine ⟨fun j => smoothed_exact o _ (d.pos j) (d.small j),
    fun j => smooth_dominated o _ hm.bound (d.pos j) (d.small j),
    fun j => adjusted_hermitian o c h.herm _,fun j => adjusted_linked o c h.linked _,?_,
    variation_growth o d _,|expense o B C c|,abs_nonneg _,?_⟩
  · apply (DecayScale.Moderate.const w.scale (chargeBound o C c)).of_bound
    exact Eventually.of_forall fun j =>
      (abs_of_nonneg (costSize_nonneg _)).trans_le (cost_bound o c C (d.pos j))
  filter_upwards [hg.close,hg.gap] with j hj he
  exact gap_after_repair o h ha (d.pos j) (d.small j) (hg.unit j) hj he

end StrongAdditivity.IntegralProbe
