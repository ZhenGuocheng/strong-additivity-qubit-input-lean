import QIT.Channels.Diamond
import QIT.States.Geometry.FuchsVdG

/-! # Comparison of trace and Bures errors independently of block size -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

/-- Bures distance with the factor two used in the preparation cost of
Hayden, Horodecki and Terhal. The fidelity here is the root fidelity. -/
def bures (ρ σ : State A) := 2 * Real.sqrt (1 - ρ.fidelity σ)

theorem trace_le_bures (ρ σ : State A) : ρ.normalizedTraceDistance σ ≤ bures ρ σ := by
  obtain ⟨z,hz,hd⟩ := PureVector.exists_purification_normalizedTraceDistance_le_sqrt_one_sub_squaredFidelity
    (σ := σ) ρ.canonicalPurification_purifies le_rfl
  have ht := (Channel.traceOutLeft A A).normalizedTraceDistance_applyState_le
    ρ.canonicalPurification.state z.state
  rw [Channel.traceOutLeft_applyState,Channel.traceOutLeft_applyState,
    show ρ.canonicalPurification.state.marginalB = ρ from
      State.ext ρ.canonicalPurification_purifies,
    show z.state.marginalB = σ from State.ext hz] at ht
  refine (ht.trans hd).trans ?_
  rw [bures,State.squaredFidelity_eq_fidelity_sq]
  have h := sub_nonneg.mpr (ρ.fidelity_le_one σ)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity,?_⟩
  rw [mul_pow,Real.sq_sqrt h]
  nlinarith [sq_nonneg (1 - ρ.fidelity σ)]

theorem bures_sq (ρ σ : State A) : (bures ρ σ)^2 ≤ 8 * ρ.normalizedTraceDistance σ := by
  have h := ρ.one_sub_squaredFidelity_le_two_mul_normalizedTraceDistance σ
  rw [State.squaredFidelity_eq_fidelity_sq] at h
  rw [bures,mul_pow,Real.sq_sqrt (sub_nonneg.mpr (ρ.fidelity_le_one σ))]
  nlinarith [mul_nonneg (ρ.fidelity_nonneg σ) (sub_nonneg.mpr (ρ.fidelity_le_one σ))]

end Preparation

end StrongAdditivity
