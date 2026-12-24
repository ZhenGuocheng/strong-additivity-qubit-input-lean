import StrongAdditivity.CostComparison
import StrongAdditivity.CostSwap

/-! # The product of the two marginals of an arbitrary four-party state -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open MarginalCost

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- The product-of-marginals comparison (eq. costproduct), for arbitrary
finite-dimensional states. The proof uses the crossed coupling of two
copies and the second-order perturbation of Schmitt, Theorem 1.1 and
Lemma 1.2 (arXiv:2612.24962). Corollary 4 takes a separate route through
Theorem 1, applied at each copy. -/
theorem cost_product (ω : State ((A × B) × (C × D))) :
    EC (pairProd ω.marginalA ω.marginalB) ≤ EC (groupPairs ω) := by
  have h := identical _ (crossed ω) (crossed_left ω) (crossed_right ω)
  rw [crossed_cost] at h
  linarith

end StrongAdditivity
