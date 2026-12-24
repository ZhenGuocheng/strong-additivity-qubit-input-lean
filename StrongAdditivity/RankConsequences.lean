import StrongAdditivity.MainResults

/-! # Rank-two marginals and qubit-input specializations of the corollaries -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

theorem EF_add_rank_two (ρ : State (B × E)) (σ : State (D × F)) (hr : ρ.matrix.rank ≤ 2) :
    EF (pairProd ρ σ) = EF ρ + EF σ := corollary_three ρ (Or.inl hr) σ

theorem rank_two_cost (ρ : State (B × E)) (σ : State (D × F)) (hr : ρ.matrix.rank ≤ 2) :
    EC ρ = EF ρ ∧ EC (pairProd ρ σ) = EF ρ + EC σ :=
  corollary_four ρ (Or.inl hr) σ

theorem rank_two_correlated (ω : State ((B × E) × (D × F))) (hr : ω.marginalA.matrix.rank ≤ 2) :
    EF ω.marginalA + EC ω.marginalB ≤ EC (groupPairs ω) :=
  corollary_four_correlated ω (Or.inl hr)

theorem qubit_roof (Φ : Channel A B) (ha : Fintype.card A ≤ 2) : StrongChannel Φ :=
  eligible_channel Φ (Or.inl ha)

/-- Strong additivity of minimum output entropy for every qubit-input channel. -/
theorem qubit_minimum [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D)
    (ha : Fintype.card A ≤ 2) : Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ :=
  corollary_two Φ Ψ (Or.inl ha)

theorem qubit_fixed (Φ : Channel A B) (Ψ : Channel C D) (ha : Fintype.card A ≤ 2)
    (τ : State (A × C)) :
    fixedChi (Φ.prod Ψ) τ ≤ fixedChi Φ τ.marginalA + fixedChi Ψ τ.marginalB -
      mutualNats ((Φ.prod Ψ).applyState τ) := (qubit_roof Φ ha).fixed Ψ τ

theorem qubit_capacity [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (Φ : Channel A B) (Ψ : Channel C D) (ha : Fintype.card A ≤ 2) :
    chi (Φ.prod Ψ) = chi Φ + chi Ψ ∧ capacity Φ = chi Φ ∧
      capacity (Φ.prod Ψ) = chi Φ + capacity Ψ := corollary_five Φ Ψ (Or.inl ha)

end StrongAdditivity
