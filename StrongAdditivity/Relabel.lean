import StrongAdditivity.Strong

/-! # Invariance under local relabelings -/

noncomputable section
namespace StrongAdditivity
open QIT

variable {A B C D E F : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

private theorem EF_relabel_le (ρ : State (A × B)) (e : A ≃ C) (f : B ≃ D) :
    EF (ρ.reindex (e.prodCongr f)) ≤ EF ρ := by
  obtain ⟨I, inst, w, x, _, hm, ht⟩ := EF_attained ρ
  have h := EF_le_mean w (fun i => (x i).reindex (e.prodCongr f))
  simp_rw [PureVector.reindex_state, State.marginalA_reindex_prodCongr, entropy_reindex] at h
  rwa [← Law.mix_reindex, hm, ht] at h

@[simp] theorem EF_relabel (ρ : State (A × B)) (e : A ≃ C) (f : B ≃ D) :
    EF (ρ.reindex (e.prodCongr f)) = EF ρ := by
  apply (EF_relabel_le ρ e f).antisymm
  have h := EF_relabel_le (ρ.reindex (e.prodCongr f)) e.symm f.symm
  change EF ((ρ.reindex (e.prodCongr f)).reindex (e.prodCongr f).symm) ≤ _ at h
  rwa [reindex_cancel] at h

@[simp] theorem EF_group_flip (ω : State ((B × E) × (D × F))) :
    EF (groupPairs (flip ω)) = EF (groupPairs ω) := by
  rw [group_flip, EF_relabel]

@[simp] theorem strong_flip_iff (ω : State ((B × E) × (D × F))) :
    StrongBound (flip ω) ↔ StrongBound ω := by
  rw [StrongBound, StrongBound, flip_left, flip_right, EF_group_flip, add_comm]

theorem pairProd_comm (ρ : State (A × B)) (σ : State (C × D)) :
    pairProd ρ σ = (pairProd σ ρ).reindex
      ((Equiv.prodComm C A).prodCongr (Equiv.prodComm D B)) := by
  apply State.ext
  ext i j
  exact mul_comm (ρ.matrix (i.1.1, i.2.1) (j.1.1, j.2.1))
    (σ.matrix (i.1.2, i.2.2) (j.1.2, j.2.2))

theorem EF_pairProd_comm (ρ : State (A × B)) (σ : State (C × D)) :
    EF (pairProd ρ σ) = EF (pairProd σ ρ) := by rw [pairProd_comm, EF_relabel]

theorem pairProd_assoc (ρ : State (A × B)) (σ : State (C × D)) (τ : State (E × F)) :
    pairProd (pairProd ρ σ) τ = (pairProd ρ (pairProd σ τ)).reindex
      ((Equiv.prodAssoc A C E).symm.prodCongr (Equiv.prodAssoc B D F).symm) := by
  apply State.ext
  ext i j
  exact mul_assoc (ρ.matrix (i.1.1.1, i.2.1.1) (j.1.1.1, j.2.1.1))
    (σ.matrix (i.1.1.2, i.2.1.2) (j.1.1.2, j.2.1.2))
    (τ.matrix (i.1.2, i.2.2) (j.1.2, j.2.2))

theorem EF_pairProd_assoc (ρ : State (A × B)) (σ : State (C × D)) (τ : State (E × F)) :
    EF (pairProd (pairProd ρ σ) τ) = EF (pairProd ρ (pairProd σ τ)) := by
  rw [pairProd_assoc, EF_relabel]

theorem pairProd_relabel_left (ρ : State (A × B)) (σ : State (E × F)) (e : A ≃ C) (f : B ≃ D) :
    pairProd (ρ.reindex (e.prodCongr f)) σ = (pairProd ρ σ).reindex
      ((e.prodCongr (Equiv.refl E)).prodCongr (f.prodCongr (Equiv.refl F))) := by
  apply State.ext
  rfl

theorem pairProd_relabel_right (ρ : State (E × F)) (σ : State (A × B)) (e : A ≃ C) (f : B ≃ D) :
    pairProd ρ (σ.reindex (e.prodCongr f)) = (pairProd ρ σ).reindex
      (((Equiv.refl E).prodCongr e).prodCongr ((Equiv.refl F).prodCongr f)) := by
  apply State.ext
  rfl

end StrongAdditivity
