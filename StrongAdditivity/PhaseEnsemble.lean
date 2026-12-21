import StrongAdditivity.Phases
import StrongAdditivity.EntropyBounds

/-! # Outcome-dependent local phases in an upper bound on formation -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {T B E : Type} [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E]

theorem weighted_entry (z : PureVector (T × (B × E))) (k : T) (i i' : B) (j : E) :
    outcome z k • (branch z k).state.matrix (i,j) (i',j) =
      z.amp (k,i,j) * star (z.amp (k,i',j)) :=
  congrArg (fun X : CMatrix (B × E) => X (i,j) (i',j)) (branch_matrix z k)

theorem shifted_entry (z : PureVector (T × (B × E))) (k : T) (i i' : B)
    (u : B → ℂ) (h : ∀ b, star (u b) * u b = 1) :
    outcome z k • (liftState (phaseIso u h) (branch z k).state.marginalA).matrix i i' =
      ∑ j, u i * z.amp (k,i,j) * star (u i' * z.amp (k,i',j)) := by
  rw [lift_matrix]
  simp only [phaseIso, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    State.marginalA_matrix, partialTraceB, Finset.mul_sum, Finset.sum_mul,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_mul_assoc, ← mul_smul_comm, weighted_entry, star_mul]
  simp [mul_assoc]

theorem EF_phase_bound (z : PureVector (T × (B × E)))
    (u : T → B → ℂ) (h : ∀ k b, star (u k b) * u k b = 1)
    (σ : State B)
    (he : ∀ i i', (∑ k, ∑ j, u k i * z.amp (k,i,j) * star (u k i' * z.amp (k,i',j))) =
      σ.matrix i i') : EF z.state.marginalB ≤ entropy σ := by
  let x := fun k => liftState (phaseIso (u k) (h k)) (branch z k).state.marginalA
  have hx : (outcome z).mix x = σ := by
    apply State.ext
    ext i i'
    rw [Law.mix_matrix, Matrix.sum_apply, ← he]
    exact Finset.sum_congr rfl fun k _ => shifted_entry z k i i' (u k) (h k)
  have hh (k : T) : entropy (x k) = entropy (branch z k).state.marginalA := by
    unfold x
    rw [← apply_left, entropy_complement, apply_right, ← entropy_complement]
  refine (EF_le_retained z).trans ?_
  have hc := entropy_concave (outcome z) x
  simp_rw [hx, hh] at hc
  exact hc

end StrongAdditivity
