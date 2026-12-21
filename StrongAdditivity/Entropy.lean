import QIT.Information.Entropy.EntropyTensorPower

/-!
# Entropy in nats

Lean-QIT's `vonNeumann` uses bits. Multiplication by `log 2` gives exactly the
natural-log expression used in the paper, including zero eigenvalues.
-/

noncomputable section
namespace StrongAdditivity
open QIT
open scoped ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def entropy (ρ : State A) : ℝ := ρ.vonNeumann * Real.log 2

theorem entropy_spectral (ρ : State A) :
    entropy ρ = -∑ i, ρ.pos.isHermitian.eigenvalues i *
      Real.log (ρ.pos.isHermitian.eigenvalues i) := by
  unfold entropy State.vonNeumann
  rw [neg_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  set t := ρ.pos.isHermitian.eigenvalues i
  by_cases ht : t = 0
  · simp [ht, xlog2]
  · rw [xlog2, ite_eq_right ht, log2, mul_assoc, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']

theorem entropy_continuous : Continuous (entropy (A := A)) :=
  State.vonNeumann_continuous.mul continuous_const

theorem entropy_nonneg (ρ : State A) : 0 ≤ entropy ρ :=
  mul_nonneg ρ.vonNeumann_nonneg (Real.log_pos one_lt_two).le

theorem entropy_le_log_card (ρ : State A) : entropy ρ ≤ Real.log (Fintype.card A) := by
  have h := mul_le_mul_of_nonneg_right ρ.vonNeumann_le_log_card (Real.log_pos one_lt_two).le
  rwa [log2, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'] at h

@[simp] theorem entropy_prod (ρ : State A) (σ : State B) :
    entropy (ρ.prod σ) = entropy ρ + entropy σ := by
  rw [entropy, State.vonNeumann_prod, add_mul]
  rfl

@[simp] theorem entropy_reindex (ρ : State A) (e : A ≃ B) :
    entropy (ρ.reindex e) = entropy ρ := by rw [entropy, State.vonNeumann_reindex]; rfl

theorem entropy_tensorPower (ρ : State A) (n : ℕ) :
    entropy (ρ.tensorPower n) = n * entropy ρ := by
  rw [entropy, State.vonNeumann_tensorPower, mul_assoc]
  rfl

theorem entropy_complement (x : PureVector (A × B)) :
    entropy x.state.marginalA = entropy x.state.marginalB := by
  rw [entropy, State.pureVector_marginalA_vonNeumann_eq_marginalB]
  rfl

/-- Pure bipartite entanglement in nats. -/
def ent (x : PureVector (A × B)) := entropy x.state.marginalA

theorem ent_continuous : Continuous (ent (A := A) (B := B)) :=
  entropy_continuous.comp (State.marginalA_continuous.comp PureVector.state_continuous)

end StrongAdditivity
