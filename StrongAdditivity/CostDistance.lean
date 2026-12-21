import StrongAdditivity.Objective
import QIT.Channels.Diamond

/-! # A dimension-independent bound for a fixed input cost -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set

variable {I : Type} [Fintype I] [DecidableEq I]

theorem cost_bound (C : CMatrix I) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ ρ : State I, |charge C ρ.matrix| ≤ L := by
  have hc := (charge_continuous C).comp State.continuous_matrix
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max b 0, le_max_right _ _, fun ρ =>
    (Real.norm_eq_abs _).symm.trans_le ((hb ρ (mem_univ _)).trans (le_max_left _ _))⟩

omit [DecidableEq I] in
theorem charge_add_smul (C M N : CMatrix I) (t : ℝ) :
    charge C (M + (t : ℂ) • N) = charge C M + t * charge C N := by
  rw [charge, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul]
  simp [charge]

theorem cost_traceDistance {C : CMatrix I} {L : ℝ}
    (hc : ∀ ρ : State I, |charge C ρ.matrix| ≤ L) (ρ σ : State I) :
    |charge C ρ.matrix - charge C σ.matrix| ≤ 2 * L * ρ.normalizedTraceDistance σ := by
  rcases (ρ.normalizedTraceDistance_nonneg σ).eq_or_lt with h | h
  · have he := State.eq_of_normalizedTraceDistance_eq_zero (rho := ρ) (sigma := σ) h.symm
    rw [← h, he, sub_self, abs_zero, mul_zero]
  let u := ρ.traceDistancePosPartState σ h
  let v := ρ.traceDistanceNegPartState σ h
  have he := congrArg (charge C)
    (State.sigma_add_normalizedTraceDistance_smul_traceDistancePosPartState_eq ρ σ h)
  rw [charge_add_smul, charge_add_smul] at he
  have hd : charge C ρ.matrix - charge C σ.matrix =
      ρ.normalizedTraceDistance σ * (charge C u.matrix - charge C v.matrix) := by
    unfold u v
    linarith
  have hb := (abs_sub _ _).trans (add_le_add (hc u) (hc v))
  rw [hd, abs_mul, abs_of_pos h, mul_comm (2 * L), two_mul]
  exact mul_le_mul_of_nonneg_left hb h.le

theorem cost_marginal_distance {C : CMatrix I} {L : ℝ} (hL : 0 ≤ L)
    (hc : ∀ ρ : State I, |charge C ρ.matrix| ≤ L)
    {A : Type} [Fintype A] [DecidableEq A] (ρ σ : State (I × A)) :
    |charge C ρ.marginalA.matrix - charge C σ.marginalA.matrix| ≤
      2 * L * ρ.normalizedTraceDistance σ := by
  refine (cost_traceDistance hc _ _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [Channel.traceOutRight_applyState] using
    (Channel.traceOutRight I A).normalizedTraceDistance_applyState_le ρ σ

end StrongAdditivity
