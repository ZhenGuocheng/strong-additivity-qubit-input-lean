import StrongAdditivity.CycleClosure
import StrongAdditivity.Capacity
import StrongAdditivity.Witness
import StrongAdditivity.ClassifiedReduction

/-! # The rank-two marginal and the two branches needed for the upper-rank bound -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- Theorem 1 under (1A). -/
theorem strong_rank_two (ω : State ((B × E) × (D × F))) (hr : ω.marginalA.matrix.rank ≤ 2) :
    EF ω.marginalA + EF ω.marginalB ≤ EF (groupPairs ω) :=
  strong_rank_two_of_scalar two_block ω hr

theorem schmidt_number_bound (Φ : Channel A B) (Ψ : Channel C D)
    (τ : State (A × C)) (hr : SchmidtNumberLE τ 2) :
    Smin Φ + Smin Ψ ≤ entropy ((Φ.prod Ψ).applyState τ) :=
  lower_on_schmidt_number_two two_block Φ Ψ τ hr

theorem six_bound (y : PureVector (Slot × (D × F))) : SixBound y := six_from_blocks six_block y

theorem upper_of_two_rows (hc : TwoRowCompression) : UpperTwoPure :=
  upper_via_classification hc six_block

end StrongAdditivity
