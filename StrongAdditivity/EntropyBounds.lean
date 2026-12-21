import StrongAdditivity.Formation
import QIT.Information.Entropy.ConditionalEntropyConcavity
import QIT.Information.AlickiFannesWinter

/-! # Entropic inequalities in natural units -/

noncomputable section
namespace StrongAdditivity
open QIT

variable {A B ι : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype ι]

@[simp] theorem entropy_pure (x : PureVector A) : entropy x.state = 0 := by
  rw [entropy, State.pureVector_vonNeumann_eq_zero, zero_mul]

theorem entropy_concave (w : Law ι) (x : ι → State A) :
    ∑ i, w i * entropy (x i) ≤ entropy (w.mix x) := by
  classical
  have h := (w.ensemble x).vonNeumann_average_ge_sum
  have hh := mul_le_mul_of_nonneg_right h (Real.log_pos one_lt_two).le
  rw [Finset.sum_mul] at hh
  simp only [mul_assoc] at hh
  exact hh

/-- The two marginal entropies upper-bound the joint entropy. -/
theorem entropy_subadditive (ρ : State (A × B)) :
    entropy ρ ≤ entropy ρ.marginalA + entropy ρ.marginalB := by
  have h := State.mutualInformation_nonneg ρ
  rw [QIT.mutualInformation, sub_nonneg] at h
  unfold entropy
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right h (Real.log_pos one_lt_two).le

def mutualNats (ρ : State (A × B)) : ℝ :=
  entropy ρ.marginalA + entropy ρ.marginalB - entropy ρ

theorem mutual_nonneg (ρ : State (A × B)) : 0 ≤ mutualNats ρ :=
  sub_nonneg.mpr (entropy_subadditive ρ)

theorem EF_le_left (ρ : State (A × B)) : EF ρ ≤ entropy ρ.marginalA := by
  obtain ⟨I, inst, w, x, _, he, hc⟩ := EF_attained ρ
  rw [← hc, ← he, Law.mix_marginalA]
  exact entropy_concave w (fun i => (x i).state.marginalA)

theorem EF_le_right (ρ : State (A × B)) : EF ρ ≤ entropy ρ.marginalB := by
  obtain ⟨I, inst, w, x, _, he, hc⟩ := EF_attained ρ
  rw [← hc, ← he, Law.mix_marginalB]
  simp_rw [entropy_complement]
  exact entropy_concave w (fun i => (x i).state.marginalB)

end StrongAdditivity
