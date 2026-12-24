import StrongAdditivity.Conditionals
import QIT.Channels.Diamond

/-! # Conditional entropy of the ensemble given its classical label -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem copied_label (z : PureVector (I × (A × B))) :
    (flip (extended (copyIso I) z)).marginalB.matrix =
      diagonal (fun i => (outcome z i : ℂ)) := by
  rw [State.marginalB_matrix,copied_blocks]
  ext i j
  by_cases h : i = j
  · subst j
    have he := (branch z i).state.marginalA.trace_eq_one
    simp [trace] at he
    simp [partialTraceA,Matrix.blockDiagonal_apply,← Finset.mul_sum,he]
  simp [partialTraceA,Matrix.blockDiagonal_apply,h]

theorem retained_conditional (z : PureVector (I × (A × B))) :
    retained z = conditional (flip (extended (copyIso I) z)) := by
  rw [conditional,entropy_diagonal _ _ (copied_label z),
    entropy_blocks _ _ _ (copied_blocks z)]
  exact (add_sub_cancel_left (shannon (outcome z)) (retained z)).symm

theorem retained_continuity (y z : PureVector (I × (A × B))) {t : ℝ}
    (h : y.state.normalizedTraceDistance z.state ≤ t) :
    |retained y - retained z| ≤
      afwContinuityModulus (Fintype.card A) t * Real.log 2 := by
  have hd := (Channel.reindex (Equiv.prodComm I A)).normalizedTraceDistance_applyState_le
    (extended (copyIso I) y) (extended (copyIso I) z)
  rw [Channel.reindex_applyState,Channel.reindex_applyState] at hd
  rw [retained_conditional,retained_conditional,conditional_bits,conditional_bits,
    ← sub_mul,abs_mul,abs_of_pos (Real.log_pos one_lt_two)]
  exact mul_le_mul_of_nonneg_right
    (State.alickiFannesWinter_conditionalEntropy _ _ _
      (hd.trans ((extended_distance _ _ _).trans h))) (Real.log_pos one_lt_two).le

end Preparation

end StrongAdditivity
