import StrongAdditivity.CostRelabel

/-! # The crossed coupling of two identical products of marginals -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def exchange (A C : Type) : ((A × C) × (A × C)) ≃ ((A × C) × (A × C)) where
  toFun x := ((x.1.1, x.2.2), (x.2.1, x.1.2))
  invFun x := ((x.1.1, x.2.2), (x.2.1, x.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

def swapped (ω : State (A × C)) := (ω.prod ω).reindex (exchange A C)

theorem swapped_left (ω : State (A × C)) :
    (swapped ω).marginalA = ω.marginalA.prod ω.marginalB := by
  apply State.ext
  ext i j
  simp [State.marginalA_matrix, State.marginalB_matrix, partialTraceA, partialTraceB,
    swapped, exchange, State.prod, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]

theorem swapped_right (ω : State (A × C)) :
    (swapped ω).marginalB = ω.marginalA.prod ω.marginalB := by
  apply State.ext
  ext i j
  simp [State.marginalA_matrix, State.marginalB_matrix, partialTraceA, partialTraceB,
    swapped, exchange, State.prod, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  exact mul_comm _ _

theorem right_reindex (e : A ≃ C) (f : B ≃ D) (ρ : State (A × B)) :
    (ρ.reindex (e.prodCongr f)).marginalB = ρ.marginalB.reindex f := by
  apply State.ext
  ext i j
  simp only [State.marginalB_matrix,partialTraceA,State.reindex_matrix,Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ => rfl

variable (ω : State ((A × B) × (C × D)))

def crossed : State (((A × C) × (B × D)) × ((A × C) × (B × D))) :=
  let e := Equiv.prodProdProdComm A B C D
  (swapped ω).reindex (e.prodCongr e)

theorem crossed_left :
    (crossed ω).marginalA = pairProd ω.marginalA ω.marginalB := by
  unfold crossed
  rw [State.marginalA_reindex_prodCongr, swapped_left]
  rfl

theorem crossed_right :
    (crossed ω).marginalB = pairProd ω.marginalA ω.marginalB := by
  unfold crossed
  rw [right_reindex, swapped_right]
  rfl

theorem crossed_cost : EC (groupPairs (crossed ω)) = 2 * EC (groupPairs ω) := by
  rw [← twice]
  symm
  exact same_cost ⟨exchange A C, exchange B D, State.ext rfl⟩

end MarginalCost

end StrongAdditivity
