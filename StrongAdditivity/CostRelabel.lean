import StrongAdditivity.Powers

/-! # Cost under relabeling and on two identical copies -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open Filter Topology
variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {E F G H : Type} [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

theorem reverse {ρ : State (A × B)} {σ : State (C × D)}
    (h : LocallySame ρ σ) : LocallySame σ ρ := by
  obtain ⟨e,f,rfl⟩ := h
  exact ⟨e.symm,f.symm,reindex_cancel _ _⟩

theorem together {ρ : State (A × B)} {σ : State (C × D)} {τ : State (E × F)} {ξ : State (G × H)}
    (h : LocallySame ρ σ) (g : LocallySame τ ξ) :
    LocallySame (pairProd ρ τ) (pairProd σ ξ) := by
  obtain ⟨e,f,rfl⟩ := h
  exact LocallySame.trans ⟨_,_,(pairProd_relabel_left ρ τ e f).symm⟩ (g.pair_left _)

theorem copies {ρ : State (A × B)} {σ : State (C × D)}
    (h : LocallySame ρ σ) (n : ℕ) :
    LocallySame (ρ.tensorPowerBipartite n) (σ.tensorPowerBipartite n) := by
  induction n with
  | zero => rw [unitPair_zero, unitPair_zero]; exact ⟨Equiv.refl _,Equiv.refl _,State.ext rfl⟩
  | succ n ih => exact together h ih

theorem same_cost {ρ : State (A × B)} {σ : State (C × D)}
    (h : LocallySame ρ σ) : EC ρ = EC σ :=
  tendsto_nhds_unique (EC_limit ρ)
    ((EC_limit σ).congr fun n => congrArg (· / (n:ℝ)) (copies h n).formation.symm)

theorem regroup (ρ : State (A × B)) (σ : State (C × D)) (τ : State (E × F)) (ξ : State (G × H)) :
    LocallySame (pairProd (pairProd ρ σ) (pairProd τ ξ))
      (pairProd (pairProd ρ τ) (pairProd σ ξ)) := by
  refine ⟨Equiv.prodProdProdComm A C E G,Equiv.prodProdProdComm B D F H,?_⟩
  apply State.ext
  ext i j
  exact mul_mul_mul_comm
    (ρ.matrix (i.1.1.1,i.2.1.1) (j.1.1.1,j.2.1.1)) (σ.matrix (i.1.2.1,i.2.2.1) (j.1.2.1,j.2.2.1))
    (τ.matrix (i.1.1.2,i.2.1.2) (j.1.1.2,j.2.1.2)) (ξ.matrix (i.1.2.2,i.2.2.2) (j.1.2.2,j.2.2.2))

theorem product_copies (ρ : State (A × B)) (σ : State (C × D)) (n : ℕ) :
    LocallySame ((pairProd ρ σ).tensorPowerBipartite n)
      (pairProd (ρ.tensorPowerBipartite n) (σ.tensorPowerBipartite n)) := by
  induction n with
  | zero =>
    rw [unitPair_zero, unitPair_zero, unitPair_zero]
    exact reverse (unit_pair_left _)
  | succ n ih => exact (ih.pair_left (pairProd ρ σ)).trans (regroup _ _ _ _)

theorem twice (ρ : State (A × B)) : EC (pairProd ρ ρ) = 2 * EC ρ := by
  have ht : Tendsto (fun n : ℕ => n+n) atTop atTop :=
    tendsto_atTop_mono (f := fun n : ℕ => n) (fun n => Nat.le_add_right n n) tendsto_id
  apply tendsto_nhds_unique (EC_limit _)
  refine (((EC_limit ρ).comp ht).const_mul 2).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  simp only [Function.comp_apply, (product_copies ρ ρ n).formation, (power_join ρ n n).formation,
    Nat.cast_add]
  have h : 0 < (n:ℝ) := by positivity
  field_simp
  ring

end MarginalCost

end StrongAdditivity
