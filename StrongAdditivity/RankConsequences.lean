import StrongAdditivity.CycleClosure
import StrongAdditivity.Capacity
import StrongAdditivity.Witness
import StrongAdditivity.SmallReduction

/-! # The rank-two marginal, qubit inputs and the cases supplied by the six-cycle -/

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

theorem EF_add_rank_two (ρ : State (B × E)) (σ : State (D × F)) (hr : ρ.matrix.rank ≤ 2) :
    EF (pairProd ρ σ) = EF ρ + EF σ := EF_add_rank_two_of_scalar two_block ρ σ hr

theorem rank_two_cost (ρ : State (B × E)) (σ : State (D × F)) (hr : ρ.matrix.rank ≤ 2) :
    EC ρ = EF ρ ∧ EC (pairProd ρ σ) = EF ρ + EC σ :=
  ⟨EC_rank_two two_block ρ hr,EC_add ρ (strongAt_rank_two two_block ρ hr) σ⟩

theorem rank_two_correlated (ω : State ((B × E) × (D × F))) (hr : ω.marginalA.matrix.rank ≤ 2) :
    EF ω.marginalA + EC ω.marginalB ≤ EC (groupPairs ω) :=
  EC_correlated ω (strongAt_rank_two two_block _ hr)

theorem qubit_roof (Φ : Channel A B) (ha : Fintype.card A ≤ 2) : StrongChannel Φ :=
  strongChannel_qubit two_block Φ ha

/-- Strong additivity of minimum output entropy for every qubit-input channel. -/
theorem qubit_minimum [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D)
    (ha : Fintype.card A ≤ 2) : Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ :=
  (qubit_roof Φ ha).minimum Ψ

theorem qubit_fixed (Φ : Channel A B) (Ψ : Channel C D) (ha : Fintype.card A ≤ 2)
    (τ : State (A × C)) :
    fixedChi (Φ.prod Ψ) τ ≤ fixedChi Φ τ.marginalA + fixedChi Ψ τ.marginalB -
      mutualNats ((Φ.prod Ψ).applyState τ) := (qubit_roof Φ ha).fixed Ψ τ

theorem qubit_capacity [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (Φ : Channel A B) (Ψ : Channel C D) (ha : Fintype.card A ≤ 2) :
    chi (Φ.prod Ψ) = chi Φ + chi Ψ ∧ capacity Φ = chi Φ ∧
      capacity (Φ.prod Ψ) = chi Φ + capacity Ψ := (qubit_roof Φ ha).communication Ψ

theorem schmidt_number_bound (Φ : Channel A B) (Ψ : Channel C D)
    (τ : State (A × C)) (hr : SchmidtNumberLE τ 2) :
    Smin Φ + Smin Ψ ≤ entropy ((Φ.prod Ψ).applyState τ) :=
  lower_on_schmidt_number_two two_block Φ Ψ τ hr

theorem six_bound (y : PureVector (Slot × (D × F))) : SixBound y := six_from_blocks six_block y

theorem cross_pure : CrossPure := cross_of_six six_block

theorem upper_of_two_rows (hc : TwoRowCompression) : UpperTwoPure :=
  upper_two_of_compression hc six_block

end StrongAdditivity
