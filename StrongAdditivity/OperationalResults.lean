import StrongAdditivity.PreparationLimit
import StrongAdditivity.MainResults
import StrongAdditivity.CostProduct

/-! # Operational versions of Corollary 4 and the product-of-marginals comparison -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- The formation formula and additivity for operational preparation cost. -/
theorem corollary_four_operational (ρ : State (A × B)) (h : Eligible ρ)
    (σ : State (C × D)) :
    operationalCost ρ = EF ρ ∧
      operationalCost (pairProd ρ σ) = EF ρ + operationalCost σ := by
  simp only [operational_eq]
  exact corollary_four ρ h σ

/-- The lower bound in the presence of correlations. The finite-copy
argument applies Theorem 1 to one copy at a time. -/
theorem corollary_four_correlated_operational (ω : State ((A × B) × (C × D)))
    (h : Eligible ω.marginalA) :
    EF ω.marginalA + operationalCost ω.marginalB ≤ operationalCost (groupPairs ω) := by
  simp only [operational_eq]
  exact corollary_four_correlated ω h

theorem cost_product_operational (ω : State ((A × B) × (C × D))) :
    operationalCost (pairProd ω.marginalA ω.marginalB) ≤
      operationalCost (groupPairs ω) := by
  simp only [operational_eq]
  exact cost_product ω

end StrongAdditivity
