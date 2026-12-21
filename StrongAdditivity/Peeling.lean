import StrongAdditivity.Criteria
import StrongAdditivity.Powers

/-!
# Removing one marginal at a time

In each induction step, the rank hypothesis is used only on the same
single-copy state. The remaining registers include a completely unrestricted
bipartite state. This extra factor absorbs the outputs of previous steps.
-/

noncomputable section
namespace StrongAdditivity
open QIT

variable {B E D F G H : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

def withTail (ω : State ((B × E) × (D × F))) (τ : State (G × H)) :
    State ((B × E) × ((D × G) × (F × H))) :=
  ((ω.prod τ).reindex (Equiv.prodAssoc (B × E) (D × F) (G × H))).reindex
    ((Equiv.refl (B × E)).prodCongr (Equiv.prodProdProdComm D F G H))

theorem withTail_left (ω : State ((B × E) × (D × F))) (τ : State (G × H)) :
    (withTail ω τ).marginalA = ω.marginalA := by
  rw [withTail, State.marginalA_reindex_prodCongr, State.reindex_refl]
  have he : ((ω.prod τ).reindex (Equiv.prodAssoc _ _ _)).marginalA =
      (ω.prod τ).marginalA.marginalA := by
    apply State.ext
    ext i j
    simp only [State.marginalA_matrix, partialTraceB, State.reindex_matrix,
      Matrix.submatrix_apply, Fintype.sum_prod_type]
    rfl
  rw [he, prod_left]

theorem withTail_right (ω : State ((B × E) × (D × F))) (τ : State (G × H)) :
    (withTail ω τ).marginalB = pairProd ω.marginalB τ := by
  apply State.ext
  ext i j
  simp [withTail, pairProd, groupPairs, State.marginalB_matrix, partialTraceA, State.prod,
    Equiv.prodAssoc, Equiv.prodProdProdComm, Finset.sum_mul]

theorem withTail_group (ω : State ((B × E) × (D × F))) (τ : State (G × H)) :
    groupPairs (withTail ω τ) = (pairProd (groupPairs ω) τ).reindex
      ((Equiv.prodAssoc B D G).prodCongr (Equiv.prodAssoc E F H)) := by
  apply State.ext
  rfl

/-- One step of the correlated-state estimate in Corollary 4. -/
theorem peel (ω : State ((B × E) × (D × F))) (h : StrongAt ω.marginalA) (τ : State (G × H)) :
    EF ω.marginalA + EF (pairProd ω.marginalB τ) ≤ EF (pairProd (groupPairs ω) τ) := by
  have hh := h _ (withTail_left ω τ)
  rwa [StrongBound, withTail_left, withTail_right, withTail_group, EF_relabel] at hh

theorem EF_exchange (ρ : State (B × E)) (σ : State (D × F)) (τ : State (G × H)) :
    EF (pairProd ρ (pairProd σ τ)) = EF (pairProd σ (pairProd ρ τ)) := by
  rw [← EF_pairProd_assoc, pairProd_comm ρ σ, pairProd_relabel_left, EF_relabel,
    EF_pairProd_assoc]

theorem power_tail_succ (ρ : State (B × E)) (n : ℕ) (τ : State (G × H)) :
    EF (pairProd (ρ.tensorPowerBipartite (n + 1)) τ) =
      EF (pairProd ρ (pairProd (ρ.tensorPowerBipartite n) τ)) :=
  EF_pairProd_assoc ρ (ρ.tensorPowerBipartite n) τ

theorem power_tail_zero (ρ : State (B × E)) (τ : State (G × H)) :
    EF (pairProd (ρ.tensorPowerBipartite 0) τ) = EF τ := by
  rw [unitPair_zero]
  exact EF_unit_left τ

/-- A finite-copy bound with a free tail for the induction. -/
theorem peel_many (ω : State ((B × E) × (D × F))) (h : StrongAt ω.marginalA) (n : ℕ) :
    ∀ {G H : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] (τ : State (G × H)),
      n * EF ω.marginalA + EF (pairProd (ω.marginalB.tensorPowerBipartite n) τ) ≤
      EF (pairProd ((groupPairs ω).tensorPowerBipartite n) τ) := by
  induction n with
  | zero =>
    intro G H _ _ _ _ τ
    rw [power_tail_zero, power_tail_zero, Nat.cast_zero, zero_mul, zero_add]
  | succ n ih =>
    intro G H _ _ _ _ τ
    rw [power_tail_succ, power_tail_succ, EF_exchange ω.marginalB]
    have hi := ih (pairProd ω.marginalB τ)
    have hp := peel ω h (pairProd ((groupPairs ω).tensorPowerBipartite n) τ)
    rw [EF_exchange ω.marginalB] at hp
    rw [Nat.cast_succ]
    linarith

theorem blockEF_correlated (ω : State ((B × E) × (D × F))) (h : StrongAt ω.marginalA) (n : ℕ) :
    n * EF ω.marginalA + blockEF ω.marginalB n ≤ blockEF (groupPairs ω) n := by
  have he := peel_many ω h n unitPair
  rw [EF_unit_right, EF_unit_right] at he
  exact he

theorem blockEF_add_tail (ρ : State (B × E)) (h : StrongAt ρ) (σ : State (D × F)) (n : ℕ) :
    ∀ {G H : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] (τ : State (G × H)),
      EF (pairProd ((pairProd ρ σ).tensorPowerBipartite n) τ) =
      n * EF ρ + EF (pairProd (σ.tensorPowerBipartite n) τ) := by
  induction n with
  | zero =>
    intro G H _ _ _ _ τ
    rw [power_tail_zero, power_tail_zero, Nat.cast_zero, zero_mul, zero_add]
  | succ n ih =>
    intro G H _ _ _ _ τ
    rw [power_tail_succ, power_tail_succ, EF_pairProd_assoc ρ σ, h.add,
      EF_exchange σ, ih, EF_exchange σ, Nat.cast_succ]
    ring

theorem blockEF_add (ρ : State (B × E)) (h : StrongAt ρ) (σ : State (D × F)) (n : ℕ) :
    blockEF (pairProd ρ σ) n = n * EF ρ + blockEF σ n := by
  have he := blockEF_add_tail ρ h σ n unitPair
  rw [EF_unit_right, EF_unit_right] at he
  exact he

theorem blockEF_single (ρ : State (B × E)) (h : StrongAt ρ) (n : ℕ) :
    blockEF ρ n = n * EF ρ := by
  induction n with
  | zero =>
    rw [blockEF, unitPair_zero, Nat.cast_zero, zero_mul]
    exact EF_unit
  | succ n ih =>
    change EF (pairProd ρ (ρ.tensorPowerBipartite n)) = _
    rw [h.add, ← blockEF, ih, Nat.cast_succ]
    ring

end StrongAdditivity
