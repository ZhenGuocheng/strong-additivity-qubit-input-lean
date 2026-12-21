import StrongAdditivity.Branches
import StrongAdditivity.Strong
import StrongAdditivity.EntropyBounds

/-!
# Local discarding and zero-entanglement marginals

Strong superadditivity is unconditional when either marginal has zero
entanglement of formation. The proof uses rank-one measurements on the
discarded registers and concavity of entropy on the other party.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B E D F I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
  [Fintype I]

private theorem EF_flip_le (ρ : State (A × B)) : EF (flip ρ) ≤ EF ρ := by
  obtain ⟨J, inst, w, x, _, he, ht⟩ := EF_attained ρ
  have h := EF_le_mean w (fun i => (x i).reindex (Equiv.prodComm A B))
  simp_rw [PureVector.reindex_state] at h
  rw [← Law.mix_reindex, he] at h
  change EF (flip ρ) ≤ ∑ i, w i * entropy (flip (x i).state).marginalA at h
  simp_rw [flip_left, ← entropy_complement] at h
  exact h.trans_eq ht

@[simp] theorem EF_flip (ρ : State (A × B)) : EF (flip ρ) = EF ρ :=
  (EF_flip_le ρ).antisymm (by simpa only [flip_twice] using EF_flip_le (flip ρ))

/-- Discard the first factor on the left of `(A × B) : E`. -/
def discard (ρ : State ((A × B) × E)) : State (B × E) :=
  (ρ.reindex (Equiv.prodAssoc A B E)).marginalB

theorem discard_mix (w : Law I) (x : I → State ((A × B) × E)) :
    discard (w.mix x) = w.mix (fun i => discard (x i)) := by
  unfold discard
  rw [Law.mix_reindex, Law.mix_marginalB]

theorem discard_right (ρ : State ((A × B) × E)) :
    (discard ρ).marginalB = ρ.marginalB := by
  apply State.ext
  ext i j
  simp [discard, State.marginalB_matrix, partialTraceA, Equiv.prodAssoc, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem discard_pure_le (x : PureVector ((A × B) × E)) :
    EF (discard x.state) ≤ entropy x.state.marginalA := by
  let z := x.reindex (Equiv.prodAssoc A B E)
  have hm : (outcome z).mix (fun i => (branch z i).state) = discard x.state := by
    rw [branch_ensemble]
    unfold z discard
    rw [PureVector.reindex_state]
  have he := EF_le_mean (outcome z) (branch z)
  rw [hm] at he
  simp_rw [entropy_complement] at he
  have hc := entropy_concave (outcome z) (fun i => (branch z i).state.marginalB)
  rw [← Law.mix_marginalB, hm, discard_right, ← entropy_complement] at hc
  exact he.trans hc

theorem EF_discard (ρ : State ((A × B) × E)) : EF (discard ρ) ≤ EF ρ := by
  obtain ⟨J, inst, w, x, _, he, ht⟩ := EF_attained ρ
  have h := EF_convex w (fun i => discard (x i).state)
  rw [← discard_mix, he] at h
  exact (h.trans (w.mean_mono (fun i _ => discard_pure_le (x i)))).trans_eq ht

theorem discard_both (ω : State ((B × E) × (D × F))) :
    flip (discard (flip (discard (groupPairs ω)))) = ω.marginalB := by
  apply State.ext
  ext i j
  simp [flip, discard, groupPairs, State.marginalB_matrix, partialTraceA, Equiv.prodAssoc,
    Equiv.prodComm, Equiv.prodProdProdComm, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem EF_marginalB_le (ω : State ((B × E) × (D × F))) :
    EF ω.marginalB ≤ EF (groupPairs ω) := by
  rw [← discard_both ω, EF_flip]
  refine (EF_discard _).trans ?_
  rw [EF_flip]
  exact EF_discard _

theorem strong_of_zero (ω : State ((B × E) × (D × F))) (hz : EF ω.marginalA = 0) :
    StrongBound ω := by
  rw [StrongBound, hz, zero_add]
  exact EF_marginalB_le _

/-- Vanishing entanglement of formation for a state admitting a finite
decomposition into pure product states. -/
theorem EF_separable (w : Law I) (x : I → PureVector A) (y : I → PureVector B) :
    EF (w.mix fun i => (x i).state.prod (y i).state) = 0 := by
  have h := EF_le_mean w (fun i => (x i).prod (y i))
  simp only [PureVector.prod_state, prod_left, entropy_pure, mul_zero, Finset.sum_const_zero] at h
  exact h.antisymm (EF_nonneg _)

theorem EF_zero_upper_one (ρ : State (A × B)) (hu : UpperRankLE (supp ρ) 1) : EF ρ = 0 := by
  obtain ⟨J, inst, w, x, hw, he, ht⟩ := EF_attained ρ
  rw [← ht]
  apply Finset.sum_eq_zero
  intro i _
  have hm := w.ket_mem_mix x (hw i)
  rw [he] at hm
  have hr := (rank_left (x i)).trans_le (hu _ hm)
  obtain ⟨y, hy⟩ := pure_of_rank_le_one _ hr
  rw [hy, entropy_pure, mul_zero]

theorem strong_upper_one (ω : State ((B × E) × (D × F)))
    (hu : UpperRankLE (supp ω.marginalA) 1) : StrongBound ω :=
  strong_of_zero ω (EF_zero_upper_one _ hu)

end StrongAdditivity
