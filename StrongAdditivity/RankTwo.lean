import StrongAdditivity.Scalar
import StrongAdditivity.RankOne

/-!
# Rank-two marginal support

Theorems in this file separate the analytic estimate in Lemma S1(i)
from all other steps of the rank-two argument.
-/

noncomputable section
namespace StrongAdditivity
open QIT

variable {B E D F : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

/-- For any orthonormal frame of a rank-two support both outcome probabilities
are positive. This applies to the chosen frame, without diagonalizing the input. -/
theorem rank_two_retained (h : TwoBlockEstimate)
    (V : ReferenceIsometry (Fin 2) (B × E)) (y : PureVector (Fin 2 × (D × F)))
    (hr : (V.applyPureVector y).state.marginalA.matrix.rank = 2) :
    EF (V.applyPureVector y).state.marginalA + retained y ≤ jointEnt V y := by
  rw [apply_left, rank_lift] at hr
  exact retained_bound V y (positive_outcome_of_full_rank y hr) (h V y)

/-- The rank-one case is independent of the analytic estimate. For rank two,
a spectral frame gives an expansion in precisely two rectangular blocks. -/
theorem pure_rank_two_of_scalar (h : TwoBlockEstimate)
    (z : PureVector ((B × E) × (D × F))) (hr : z.state.marginalA.matrix.rank ≤ 2) :
    PureBound z := by
  rcases hr.eq_or_lt with hr | hr
  · obtain ⟨V, y, rfl⟩ := rank_expansion (I := Fin 2) z hr.symm
    rw [PureBound, apply_right]
    exact (add_le_add le_rfl (EF_le_retained y)).trans (rank_two_retained h V y hr)
  · exact (pure_rank_one_equality z (Nat.le_of_lt_succ hr)).le

/-- Theorem 1A, conditional only on the two-block scalar comparison. -/
theorem strong_rank_two_of_scalar (h : TwoBlockEstimate)
    (ω : State ((B × E) × (D × F))) (hr : ω.marginalA.matrix.rank ≤ 2) :
    EF ω.marginalA + EF ω.marginalB ≤ EF (groupPairs ω) :=
  strong_of_pure_on_support ω fun z hz =>
    pure_rank_two_of_scalar h z ((rank_mono hz).trans hr)

/-- Corollary 3 for a rank-two state and an unrestricted partner. -/
theorem EF_add_rank_two_of_scalar (h : TwoBlockEstimate)
    (ρ : State (B × E)) (σ : State (D × F)) (hr : ρ.matrix.rank ≤ 2) :
    EF (pairProd ρ σ) = EF ρ + EF σ :=
  EF_add_of_strong ρ σ (strong_rank_two_of_scalar h _ (by rw [prod_left]; exact hr))

end StrongAdditivity
