import StrongAdditivity.LabelConditional
import StrongAdditivity.EnsembleTag
import QIT.States.Geometry.FuchsVdG

/-! # A dimension bound for the continuity of entanglement of formation -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

def penalty (a : ℕ) (t : ℝ) : ℝ := afwContinuityModulus a t * Real.log 2

/-- A continuity bound independent of the size of the ensemble.
The purification step accounts for the square root of the error. -/
theorem formation_continuity (ρ σ : State (A × B)) {t : ℝ} (ht : 0 ≤ t)
    (h : 2 * ρ.normalizedTraceDistance σ ≤ t ^ 2) :
    EF σ ≤ EF ρ + penalty (Fintype.card A) t := by
  classical
  obtain ⟨I,inst,w,x,_,hm,he⟩ := EF_attained ρ
  let y := tagged (A × B) w x
  have hp : y.Purifies ρ := congrArg State.matrix ((tagged_marginal _ w x).trans hm)
  have hc : Fintype.card (A × B) ≤ Fintype.card (I ⊕ (A × B)) := by
    rw [Fintype.card_sum]
    omega
  obtain ⟨z,hz,hd⟩ := PureVector.exists_purification_normalizedTraceDistance_le_sqrt_two_mul_normalizedTraceDistance
    (σ := σ) hp hc
  have hz' : z.state.marginalB = σ := State.ext hz
  have ha := (abs_le.mp (retained_continuity y z
    (hd.trans ((Real.sqrt_le_iff).mpr ⟨ht,h⟩)))).1
  have hb := EF_le_retained z
  rw [hz'] at hb
  have hy : retained y = EF ρ := (tagged_cost _ w x).trans he
  unfold penalty
  linarith

end Preparation

end StrongAdditivity
