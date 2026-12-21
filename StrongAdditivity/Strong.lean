import StrongAdditivity.Formation
import StrongAdditivity.Wires

/-!
# Pure-to-mixed reduction and the product consequence

Strong superadditivity for a specific four-party state follows from a pure-state
bound on its left support. The reverse inequality on products is unconditional.
-/

noncomputable section
namespace StrongAdditivity
open QIT

variable {B E D F ι : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] [Fintype ι]

def StrongBound (ω : State ((B × E) × (D × F))) : Prop :=
  EF ω.marginalA + EF ω.marginalB ≤ EF (groupPairs ω)

def PureBound (z : PureVector ((B × E) × (D × F))) : Prop :=
  EF z.state.marginalA + EF z.state.marginalB ≤ entropy (groupPairs z.state).marginalA

@[simp] theorem EF_group_pure (z : PureVector ((B × E) × (D × F))) :
    EF (groupPairs z.state) = entropy (groupPairs z.state).marginalA := by
  unfold groupPairs
  rw [← PureVector.reindex_state, EF_pure]

theorem strong_pure_iff (z : PureVector ((B × E) × (D × F))) :
    StrongBound z.state ↔ PureBound z := by
  rw [StrongBound, EF_group_pure, PureBound]

theorem pureBound_flip_iff (z : PureVector ((B × E) × (D × F))) :
    PureBound (z.reindex (Equiv.prodComm _ _)) ↔ PureBound z := by
  rw [PureBound, PureVector.reindex_state]
  change EF (flip z.state).marginalA + EF (flip z.state).marginalB ≤
    entropy (groupPairs (flip z.state)).marginalA ↔ PureBound z
  rw [flip_left, flip_right, entropy_group_flip, add_comm, PureBound]

/-- An ensemble chosen across `BD : EF` can be pulled back to the original order.
The positive-weight marginals retain their supports inside `supp ω_BE`. -/
theorem strong_of_pure_on_support (ω : State ((B × E) × (D × F)))
    (h : ∀ z : PureVector ((B × E) × (D × F)),
      supp z.state.marginalA ≤ supp ω.marginalA → PureBound z) : StrongBound ω := by
  obtain ⟨I, inst, w, y, _, hy, ht⟩ := EF_attained (groupPairs ω)
  let z (i : I) := (y i).reindex (Equiv.prodProdProdComm B D E F)
  have hz (i : I) : (z i).state = groupPairs (y i).state :=
    (y i).reindex_state _
  have hm : w.mix (fun i => (z i).state) = ω := by
    simp_rw [hz]
    rw [← group_mix, hy, group_twice]
  have ha : w.mix (fun i => (z i).state.marginalA) = ω.marginalA :=
    (w.mix_marginalA (fun i => (z i).state)).symm.trans (congrArg State.marginalA hm)
  have hb : w.mix (fun i => (z i).state.marginalB) = ω.marginalB :=
    (w.mix_marginalB (fun i => (z i).state)).symm.trans (congrArg State.marginalB hm)
  have h1 := EF_convex w (fun i => (z i).state.marginalA)
  have h2 := EF_convex w (fun i => (z i).state.marginalB)
  rw [ha] at h1
  rw [hb] at h2
  unfold StrongBound
  refine (add_le_add h1 h2).trans ?_
  rw [← ht, ← Finset.sum_add_distrib]
  simp_rw [← mul_add]
  apply w.mean_mono
  intro i hi
  have hs := w.supp_le_mix (fun j => (z j).state.marginalA) hi
  rw [ha] at hs
  have hh := h (z i) hs
  unfold PureBound at hh
  rwa [hz i, group_twice, ← hz i] at hh

/-- The two rank conditions are inherited by all the pure summands needed
in the reduction. -/
theorem strong_of_pure (ω : State ((B × E) × (D × F))) (hω : Eligible ω.marginalA)
    (h : ∀ z : PureVector ((B × E) × (D × F)), Eligible z.state.marginalA → PureBound z) :
    StrongBound ω :=
  strong_of_pure_on_support ω fun z hz => h z (hω.of_subset hz)

/-- Products of two pure states have additive entanglement. -/
theorem EF_pairProd_pure (x : PureVector (B × E)) (y : PureVector (D × F)) :
    EF (pairProd x.state y.state) =
      entropy x.state.marginalA + entropy y.state.marginalA := by
  calc
    EF (pairProd x.state y.state) = entropy (pairProd x.state y.state).marginalA := by
      unfold pairProd
      rw [← PureVector.prod_state, EF_group_pure]
    _ = _ := by rw [pairProd_left, entropy_prod]

theorem EF_pairProd_pure_left_le (x : PureVector (B × E)) (σ : State (D × F)) :
    EF (pairProd x.state σ) ≤ entropy x.state.marginalA + EF σ := by
  obtain ⟨I, inst, w, y, _, he, ht⟩ := EF_attained σ
  have h := EF_convex w (fun i => pairProd x.state (y i).state)
  simp_rw [EF_pairProd_pure, mul_add] at h
  rw [← pairProd_mix_right, he, Finset.sum_add_distrib, w.mean_const, ht] at h
  exact h

/-- The upper bound in Corollary 3, with no rank restrictions. -/
theorem EF_subadditive (ρ : State (B × E)) (σ : State (D × F)) :
    EF (pairProd ρ σ) ≤ EF ρ + EF σ := by
  obtain ⟨I, inst, w, x, _, he, ht⟩ := EF_attained ρ
  have h := EF_convex w (fun i => pairProd (x i).state σ)
  rw [← pairProd_mix_left, he] at h
  have h' := h.trans (w.mean_mono (g := fun i => entropy (x i).state.marginalA + EF σ)
    (fun i _ => EF_pairProd_pure_left_le (x i) σ))
  simp_rw [mul_add] at h'
  rwa [Finset.sum_add_distrib, ht, w.mean_const] at h'

theorem EF_add_of_strong (ρ : State (B × E)) (σ : State (D × F))
    (h : StrongBound (ρ.prod σ)) : EF (pairProd ρ σ) = EF ρ + EF σ := by
  apply (EF_subadditive ρ σ).antisymm
  unfold StrongBound at h
  rwa [prod_left, prod_right] at h

end StrongAdditivity
