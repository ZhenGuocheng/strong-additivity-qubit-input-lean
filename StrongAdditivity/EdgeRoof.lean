import StrongAdditivity.Phases
import StrongAdditivity.FixedStatistics

/-! # The upper bound on the roof for a three-edge support -/

noncomputable section
namespace StrongAdditivity
open QIT

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

/-- Every pure state in the chosen ensemble has precisely the entropy of
the vector with the square roots of the three probabilities. -/
theorem edge_ensemble {V : ReferenceIsometry Tri (Tri × Tri)} (hV : EdgeFrame V)
    (ρ : State Tri) :
    ∃ (J : Type) (_ : Fintype J) (w : Law J) (x : J → PureVector (Tri × Tri)),
      (∀ j, 0 < w j) ∧ w.mix (fun j => (x j).state) = liftState V ρ ∧
      ∀ j, ent (x j) = signal V.outputChannel (rootKet (diagProb ρ)) := by
  obtain ⟨J, inst, w, x, hw, he, hd⟩ := fixed_diagonal ρ (by simp [Tri])
  refine ⟨J, inst, w, fun j => liftKet V (x j), hw, ?_, ?_⟩
  · simp_rw [liftKet_state]
    rw [← lift_mix, he]
  · intro j
    rw [← edge_signal hV (x j) (hd j), ent, liftKet_state, signal, output_eq_left]

theorem edge_roof {V : ReferenceIsometry Tri (Tri × Tri)} (hV : EdgeFrame V)
    (ρ : State Tri) :
    EF (liftState V ρ) ≤ signal V.outputChannel (rootKet (diagProb ρ)) := by
  obtain ⟨J, inst, w, x, _, he, hx⟩ := edge_ensemble hV ρ
  have h := EF_le_mean w x
  rw [he] at h
  change EF _ ≤ ∑ j, w j * ent (x j) at h
  simp_rw [hx, w.mean_const] at h
  exact h

def FilteredBound (V : ReferenceIsometry Tri (Tri × Tri)) (y : PureVector (Tri × (D × F))) :=
  signal V.outputChannel (rootKet (outcome y)) + retained y ≤ jointEnt V y

theorem edge_pure {V : ReferenceIsometry Tri (Tri × Tri)} (hV : EdgeFrame V)
    (y : PureVector (Tri × (D × F))) (h : FilteredBound V y) :
    PureBound (V.applyPureVector y) := by
  have hh := edge_roof hV y.state.marginalA
  rw [diag_eq_outcome] at hh
  rw [PureBound, apply_left, apply_right]
  exact (add_le_add hh (EF_le_retained y)).trans h

theorem strong_on_edges {V : ReferenceIsometry Tri (Tri × Tri)} (hV : EdgeFrame V)
    (hf : ∀ y : PureVector (Tri × (D × F)), FilteredBound V y)
    (ω : State ((Tri × Tri) × (D × F))) (h : supp ω.marginalA ≤ V.matrix.mulVecLin.range) :
    StrongBound ω := by
  apply strong_of_pure_on_support
  intro z hz
  obtain ⟨y, rfl⟩ := expand_in V z (hz.trans h)
  exact edge_pure hV y (hf y)

end StrongAdditivity
