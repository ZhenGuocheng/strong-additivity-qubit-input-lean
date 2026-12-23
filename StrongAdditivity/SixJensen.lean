import StrongAdditivity.GainCurvature
import StrongAdditivity.PrescribedModuli
import Mathlib.Analysis.Convex.Jensen

/-! # Closed-simplex consequences and the supporting-cost proof of the six-block bound -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set Filter Topology

theorem regularized_concave {ε : ℝ} (hε : 0 < ε) :
    ConcaveOn ℝ (lawDomain Slot) (gainAt ε) := by
  exact (Six.closed_regularized hε.le).subset (fun _ hp => hp.1) (convex_lawDomain Slot)

theorem gain_concave : ConcaveOn ℝ (lawDomain Slot) (gainAt 0) :=
  (Six.closed_concave).subset (fun _ hp => hp.1) (convex_lawDomain Slot)

theorem six_concavity : SixConcavity := by
  intro J hJ w q p hp
  have hj := gain_concave.le_map_sum (w := w.weight) (p := fun j => (q j).weight)
    (fun i _ => w.nonneg i) w.sum (fun i _ => (q i).property)
  simp only [hp, smul_eq_mul, gainAt_zero] at hj
  exact hj

theorem six_from_blocks (hs : SixBlockEstimate)
    {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (y : PureVector (Slot × (D × F))) : SixBound y :=
  Six.prescribed_moduli hs y

theorem scaled_of_blocks (hs : SixBlockEstimate)
    {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (d : Tri → ℝ) (hd : ∀ i, 0 < d i)
    (ω : State ((Tri × Tri) × (D × F)))
    (h : supp ω.marginalA ≤ (EdgeWeights.scaled d hd).frame.matrix.mulVecLin.range) :
    StrongBound ω := strong_scaled_of_six d hd (six_from_blocks hs) ω h

end StrongAdditivity
