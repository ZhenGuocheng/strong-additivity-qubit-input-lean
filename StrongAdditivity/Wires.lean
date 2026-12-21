import StrongAdditivity.Mixture
import StrongAdditivity.Entropy

/-!
# Regrouping four registers

The input order throughout is `(B × E) × (D × F)`. Regrouping changes the
bipartition to `(B × D) × (E × F)`, leaving the four systems unchanged.
-/

noncomputable section
namespace StrongAdditivity
open QIT

variable {B E D F ι : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] [Fintype ι]

theorem reindex_twice (ρ : State B) (e : B ≃ E) (f : E ≃ D) :
    (ρ.reindex e).reindex f = ρ.reindex (e.trans f) := by
  apply State.ext
  rfl

@[simp] theorem reindex_cancel (ρ : State B) (e : B ≃ E) :
    (ρ.reindex e).reindex e.symm = ρ := by
  rw [reindex_twice, Equiv.self_trans_symm, State.reindex_refl]

@[simp] theorem prod_left (ρ : State B) (σ : State E) : (ρ.prod σ).marginalA = ρ :=
  State.ext (State.partialTraceB_prod ρ σ)

@[simp] theorem prod_right (ρ : State B) (σ : State E) : (ρ.prod σ).marginalB = σ :=
  State.ext (State.partialTraceA_prod ρ σ)

def groupPairs (ω : State ((B × E) × (D × F))) : State ((B × D) × (E × F)) :=
  ω.reindex (Equiv.prodProdProdComm B E D F)

@[simp] theorem group_twice (ω : State ((B × E) × (D × F))) :
    groupPairs (groupPairs ω) = ω := by
  apply State.ext
  rfl

def pairProd (ρ : State (B × E)) (σ : State (D × F)) := groupPairs (ρ.prod σ)

theorem group_mix (w : Law ι) (x : ι → State ((B × E) × (D × F))) :
    groupPairs (w.mix x) = w.mix fun i => groupPairs (x i) :=
  w.mix_reindex x _

theorem pairProd_mix_left (w : Law ι) (x : ι → State (B × E)) (σ : State (D × F)) :
    pairProd (w.mix x) σ = w.mix fun i => pairProd (x i) σ := by
  unfold pairProd
  rw [Law.mix_prod_left, group_mix]

theorem pairProd_mix_right (w : Law ι) (ρ : State (B × E)) (x : ι → State (D × F)) :
    pairProd ρ (w.mix x) = w.mix fun i => pairProd ρ (x i) := by
  unfold pairProd
  rw [Law.mix_prod_right, group_mix]

@[simp] theorem group_pairProd (ρ : State (B × E)) (σ : State (D × F)) :
    groupPairs (pairProd ρ σ) = ρ.prod σ := group_twice _

@[simp] theorem pairProd_left (ρ : State (B × E)) (σ : State (D × F)) :
    (pairProd ρ σ).marginalA = ρ.marginalA.prod σ.marginalA := by
  apply State.ext
  ext i j
  simp [pairProd, groupPairs, State.prod, State.marginalA_matrix, partialTraceB,
    Equiv.prodProdProdComm, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem group_left_left (ω : State ((B × E) × (D × F))) :
    (groupPairs ω).marginalA.marginalA = ω.marginalA.marginalA := by
  apply State.ext
  ext i j
  simp only [groupPairs, State.marginalA_matrix, partialTraceB, State.reindex_matrix,
    Matrix.submatrix_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  rfl

theorem group_left_right (ω : State ((B × E) × (D × F))) :
    (groupPairs ω).marginalA.marginalB = ω.marginalB.marginalA := by
  apply State.ext
  ext i j
  simp only [groupPairs, State.marginalA_matrix, State.marginalB_matrix, partialTraceB,
    partialTraceA, State.reindex_matrix, Matrix.submatrix_apply, Fintype.sum_prod_type]
  symm
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rfl

def flip (ρ : State (B × E)) : State (E × B) := ρ.reindex (Equiv.prodComm B E)

@[simp] theorem flip_left (ρ : State (B × E)) : (flip ρ).marginalA = ρ.marginalB := by
  apply State.ext
  rfl

@[simp] theorem flip_right (ρ : State (B × E)) : (flip ρ).marginalB = ρ.marginalA := by
  apply State.ext
  rfl

@[simp] theorem flip_twice (ρ : State (B × E)) : flip (flip ρ) = ρ := by
  apply State.ext
  rfl

theorem group_flip (ω : State ((B × E) × (D × F))) :
    groupPairs (flip ω) = (groupPairs ω).reindex
      (Equiv.prodCongr (Equiv.prodComm B D) (Equiv.prodComm E F)) := by
  apply State.ext
  rfl

theorem entropy_group_flip (ω : State ((B × E) × (D × F))) :
    entropy (groupPairs (flip ω)).marginalA = entropy (groupPairs ω).marginalA := by
  rw [group_flip, State.marginalA_reindex_prodCongr, entropy_reindex]

end StrongAdditivity
