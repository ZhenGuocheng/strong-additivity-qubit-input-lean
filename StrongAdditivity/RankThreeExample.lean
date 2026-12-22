import StrongAdditivity.DickeWeights
import StrongAdditivity.ThreeFailure
import StrongAdditivity.PauliEnsemble
import StrongAdditivity.TwoRow

/-! # Rank three separates the retained Bell average from the convex roof -/

noncomputable section
namespace StrongAdditivity.RankThree
open QIT Matrix
open scoped ComplexOrder

theorem upper_rank_BE : UpperRankLE (supp ζ.state.marginalA) 2 :=
  fun x _ => (coeff x).rank_le_card_height.trans (Fintype.card_fin 2).le

theorem strong_bound :
    EF ζ.state.marginalA + EF ζ.state.marginalB ≤ EF (groupPairs ζ.state) :=
  strong_upper_two ζ.state upper_rank_BE

/-- In a single decomposition, the entropy bound using the retained Bell average
fails even with the minimum support entropy in place of the first roof. -/
theorem counterexample :
    let T := rotate V
    let y := coherent (rotate W)
    let ω := (T.applyPureVector y).state
    ω = ζ.state ∧ ω.marginalA.matrix.rank = 3 ∧ ω.marginalB.matrix.rank = 3 ∧
    UpperRankLE (supp ω.marginalA) 2 ∧
    (∀ i : Tri, outcome y i = 1/3 ∧ ent (branch y i) = Real.log 2) ∧
    EF ω.marginalB = 0 ∧ EF ω.marginalA + EF ω.marginalB ≤ EF (groupPairs ω) ∧
    EF ω.marginalA + retained y > jointEnt T y ∧
    (∀ x : PureVector (Q × E), x.amp ∈ supp ω.marginalA → ent x + retained y > jointEnt T y) ∧
    Real.binEntropy (1/4) + retained y - jointEnt T y = 1/4 * Real.log (4096/2187) := by
  dsimp only
  rw [bell_decomposition]
  refine ⟨rfl,rank_three.1,rank_three.2,upper_rank_BE,?_,formation_DF,strong_bound,
    retained_fails,minimum_fails,?_⟩
  · exact fun i => ⟨(bell_measurement i).1,(bell_measurement i).2.2⟩
  · rw [jointEnt,bell_decomposition]
    exact minimum_excess

end StrongAdditivity.RankThree
