import StrongAdditivity.UncutFlow
import StrongAdditivity.SmallCommutator

/-! # Polynomial growth of the discarded integral constant along the maximizing sequence -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples DecayScale Set
open scoped Matrix.Norms.L2Operator
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B]
    [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : Ordering u} {c a : ℝ} {N W : w.Operators} {i k : I} {m : LinkKind}
    {b : Bool} {d : ℕ}

theorem sample_compare (w : u.Samples K C) (m : LinkKind) (i : I) (j : ℕ) :
    comparableAt m (w.scale.x j) (w.block i j) (w.block (neighbor u m i) j) := by
  cases m
  · exact (w j).compare.1 i
  · exact (w j).compare.2 i

theorem sample_compare_rev (w : u.Samples K C) (m : LinkKind) (i : I) (j : ℕ) :
    comparableAt m (w.scale.x j) (w.block (neighbor u m i) j) (w.block i j) := by
  simpa only [reverse_neighbor] using sample_compare w m (neighbor u m i) j

theorem moderate_tail (hl : w.LinkActions N W) (i k : I) :
    w.scale.Moderate (fun j => fourierTailCost (w.scale.x j)
      (w.block k j) (w.block i j) (N k j) (N i j)) := by
  have he := (Moderate.inv_scale w.scale).sqrt.mul (w.block_hs i)
  have h₀ := (Moderate.const w.scale 8).mul ((w.block_hs k).add he)
  exact (Moderate.add (hl.left k) (hl.relative i)).mul h₀

theorem connector_eq (w : u.Samples K C) (m : LinkKind) (i k : I) (j : ℕ) :
    w.connector m k i j = linkV m (w.block k j) (w.block i j) := by
  cases m <;> rfl

theorem transport_eq (w : u.Samples K C) (N : w.Operators) (m : LinkKind)
    (i : I) (τ : ℕ → ℝ) (j : ℕ) :
    let k := neighbor u m i
    w.transportError N m i τ j = linkError (N k j) (N i j) (w.block i j)
      (linkFlow (w.block k j) (w.block i j) (linkV m (w.block k j) (w.block i j)) (τ j)) := by
  simp only [transportError,propagator_eq,connector_eq]
  rfl

end StrongAdditivity.IntegralProbe
