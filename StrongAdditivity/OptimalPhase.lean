import StrongAdditivity.PhaseMinimum
import StrongAdditivity.PowerComparison

/-! # Entropy at the alternating choice of phases -/

noncomputable section
namespace StrongAdditivity
open QIT

theorem signed_phase_minimum : phaseMinimum := Six.optimal_phases

theorem scaled_from_comparisons (hs : SixBlockEstimate) (hc : SixConcavity)
    {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (d : Tri → ℝ) (hd : ∀ i, 0 < d i)
    (ω : State ((Tri × Tri) × (D × F)))
    (h : supp ω.marginalA ≤ (EdgeWeights.scaled d hd).frame.matrix.mulVecLin.range) :
    StrongBound ω := strong_scaled_of_scalar hs signed_phase_minimum hc d hd ω h

end StrongAdditivity
