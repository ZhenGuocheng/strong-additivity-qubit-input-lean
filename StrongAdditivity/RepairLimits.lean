import StrongAdditivity.GaugeContinuous
import StrongAdditivity.ObjectiveLimit
import StrongAdditivity.RepairOptimal

/-! # Limits for the repaired maximizers in matched coordinates -/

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

theorem Repair.limits (h : CycleData u K C a) (ha : a ≤ 1/2) (hr : Repair w o c Y) :
    Tendsto (fun j => tupleMass (w j).Y) atTop (𝓝 1) ∧
    Tendsto (fun j => objective o K C (w j).Y) atTop (𝓝 c) := by
  have hu : Tendsto (fun j => tupleMass (Y j)) atTop (𝓝 1) := by
    simp only [hr.unit]; exact tendsto_const_nhds
  have hv : Tendsto (fun j => objective o K C (Y j)) atTop (𝓝 c) := by
    simpa only [sub_sub_cancel,sub_zero] using
      (tendsto_const_nhds (x := c)).sub hr.gap.tendsto
  have he : Tendsto (fun j => tupleMass ((w j).Y - Y j)) atTop (𝓝 0) := by
    simpa only [distance,Real.sq_sqrt (tupleMass_nonneg _),zero_pow (by decide : (2:ℕ) ≠ 0)]
      using hr.close.tendsto.pow 2
  exact ⟨mass_convergence (W := fun j => (w j).Y) hu he,
    objective_convergence (W := fun j => (w j).Y) o h ha hu he hv⟩

theorem Repair.changed (h : CycleData u K C a) (ha : a ≤ 1/2) (hr : Repair w o c Y)
    {N R : w.Tuples} (hg : ∀ j, Gauge u (N j) (R j)) :
    Tendsto (fun j => tupleMass (changeBlocks (N j) (R j) (w j).Y)) atTop (𝓝 1) ∧
    Tendsto (fun j => objective o K C (changeBlocks (N j) (R j) (w j).Y)) atTop (𝓝 c) := by
  simp only [fun j => (hg j).mass (w j).Y,fun j => gauge_objective (hg j) h o (w j).Y]
  exact hr.limits h ha

end StrongAdditivity.IntegralProbe
