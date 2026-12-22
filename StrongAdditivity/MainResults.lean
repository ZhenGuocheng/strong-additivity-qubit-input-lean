import StrongAdditivity.TwoRow

/-! # The two alternatives in Theorem 1 and Corollaries 2–5 -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- A joint-rank or upper-Schmidt-rank condition on a single marginal
suffices for every four-party extension of that marginal. -/
theorem strong_at (ρ : State (B × E)) (h : Eligible ρ) : StrongAt ρ :=
  strongAt_of_eligible two_block upper_two_pure ρ h

/-- The inequality retaining the average in the chosen orthonormal frame. -/
theorem retained_two (V : ReferenceIsometry (Fin 2) (B × E))
    (y : PureVector (Fin 2 × (D × F)))
    (hr : (V.applyPureVector y).state.marginalA.matrix.rank = 2) :
    EF (V.applyPureVector y).state.marginalA + retained y ≤ jointEnt V y :=
  rank_two_retained two_block V y hr

/-- The stronger form with classical relative entropy. -/
theorem retained_two_kl (V : ReferenceIsometry (Fin 2) (B × E))
    (y : PureVector (Fin 2 × (D × F))) (hp : ∀ i, 0 < outcome y i) :
    klRoof V.outputChannel (outcome y) y.state.marginalA + retained y ≤ jointEnt V y :=
  kl_bound V y hp (two_block V y)

theorem eligible_channel (Φ : Channel A B)
    (h : Fintype.card A ≤ 2 ∨ PureOutputRankLE Φ 2) : StrongChannel Φ :=
  h.elim (strongChannel_qubit two_block Φ) (strongChannel_output_rank upper_two_pure Φ)

/-- Corollary 2. The partner has unrestricted finite dimensions. -/
theorem corollary_two [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ PureOutputRankLE Φ 2) :
    Smin (Φ.prod Ψ) = Smin Φ + Smin Ψ :=
  (eligible_channel Φ h).minimum Ψ

/-- Corollary 3. -/
theorem corollary_three (ρ : State (B × E)) (h : Eligible ρ) (σ : State (D × F)) :
    EF (pairProd ρ σ) = EF ρ + EF σ :=
  StrongAt.add (strong_at ρ h) σ

/-- Corollary 4, including an arbitrary second factor. -/
theorem corollary_four (ρ : State (B × E)) (h : Eligible ρ) (σ : State (D × F)) :
    EC ρ = EF ρ ∧ EC (pairProd ρ σ) = EF ρ + EC σ :=
  EC_eligible two_block upper_two_pure ρ h σ

/-- Corollary 4 for correlated states. -/
theorem corollary_four_correlated (ω : State ((B × E) × (D × F))) (h : Eligible ω.marginalA) :
    EF ω.marginalA + EC ω.marginalB ≤ EC (groupPairs ω) :=
  EC_correlated_eligible two_block upper_two_pure ω h

/-- The fixed-average inequality with the mutual information term. -/
theorem fixed_with_mutual (V : ReferenceIsometry A (B × E)) (Ψ : Channel C D)
    (τ : State (A × C))
    (h : τ.marginalA.matrix.rank ≤ 2 ∨ UpperRankLE (imageSpace V (supp τ.marginalA)) 2) :
    fixedChi (V.outputChannel.prod Ψ) τ ≤
      fixedChi V.outputChannel τ.marginalA + fixedChi Ψ τ.marginalB -
        mutualNats ((V.outputChannel.prod Ψ).applyState τ) :=
  fixedChi_on_support two_block upper_two_pure V Ψ τ h

/-- Corollary 5, local to the support of the given average input. -/
theorem corollary_five_local (V : ReferenceIsometry A (B × E)) (Ψ : Channel C D)
    (τ : State (A × C))
    (h : τ.marginalA.matrix.rank ≤ 2 ∨ UpperRankLE (imageSpace V (supp τ.marginalA)) 2) :
    fixedChi (V.outputChannel.prod Ψ) τ ≤
      fixedChi V.outputChannel τ.marginalA + fixedChi Ψ τ.marginalB :=
  (fixed_with_mutual V Ψ τ h).trans (sub_le_self _ (mutual_nonneg _))

theorem corollary_five_fixed (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ PureOutputRankLE Φ 2) (τ : State (A × C)) :
    fixedChi (Φ.prod Ψ) τ ≤ fixedChi Φ τ.marginalA + fixedChi Ψ τ.marginalB :=
  (eligible_channel Φ h).fixed_le Ψ τ

/-- The block identity at every finite length, before passing to the HSW limit. -/
theorem eligible_block_chi [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (Φ : Channel A B) (Ψ : Channel C D)
    (h : Fintype.card A ≤ 2 ∨ PureOutputRankLE Φ 2) (n : ℕ) :
    blockChi (Φ.prod Ψ) n = n * chi Φ + blockChi Ψ n :=
  (eligible_channel Φ h).blockChi_add Ψ n

/-- Corollary 5, one-shot Holevo information and operational classical capacity in nats. -/
theorem corollary_five [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D]
    (Φ : Channel A B) (Ψ : Channel C D) (h : Fintype.card A ≤ 2 ∨ PureOutputRankLE Φ 2) :
    chi (Φ.prod Ψ) = chi Φ + chi Ψ ∧ capacity Φ = chi Φ ∧
      capacity (Φ.prod Ψ) = chi Φ + capacity Ψ :=
  (eligible_channel Φ h).communication Ψ

end StrongAdditivity
