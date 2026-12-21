import StrongAdditivity.EntryComparison
import StrongAdditivity.PowerComparison

/-! # Entropy at the alternating choice of phases -/

noncomputable section
namespace StrongAdditivity
open QIT

theorem signed_phase_minimum : phaseMinimum := by
  intro x
  simp only [signal, output_eq_left, ← liftKet_state]
  exact entropy_of_moments (triangleState x) (triangleState (signedPartner x))
    (fun n => ((triangle_comparison x).pow n).trace)

theorem scaled_from_comparisons (hs : SixBlockEstimate) (hc : SixConcavity)
    {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (d : Tri → ℝ) (hd : ∀ i, 0 < d i)
    (ω : State ((Tri × Tri) × (D × F)))
    (h : supp ω.marginalA ≤ (EdgeWeights.scaled d hd).frame.matrix.mulVecLin.range) :
    StrongBound ω := strong_scaled_of_scalar hs signed_phase_minimum hc d hd ω h

end StrongAdditivity
