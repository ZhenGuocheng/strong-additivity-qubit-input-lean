import StrongAdditivity.Flags
import StrongAdditivity.Parallel
import QIT.Information.AlickiFannesWinter

/-!
# Conditional-entropy form of the normalized objective

The untouched register is the same in the two conditional entropies.
The continuity modulus therefore only involves the fixed label and output
dimensions, even along a sequence of growing block sizes.
-/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

def reflIso (A : Type) [Fintype A] [DecidableEq A] : ReferenceIsometry A A :=
  ⟨1, by simp⟩

theorem reflIso_channel (A : Type) [Fintype A] [DecidableEq A] :
    Channel.ofReferenceIsometry (reflIso A) = Channel.idChannel A := by
  apply channel_ext
  apply LinearMap.ext
  intro M
  rw [Channel.ofReferenceIsometry_map, MatrixMap.ofReferenceIsometry_apply,
    Channel.idChannel_map_eq_linearMap_id]
  simp [reflIso]

theorem extended_eq (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F))) :
    extended V y =
      (V.outputChannel.prod (reflIso (D × F)).outputChannel).applyState y.state := by
  rw [output_joint]
  have hh : liftState (V.prod (reflIso (D × F))) y.state = (V.applyPureVector y).state := by
    unfold liftState
    rw [iso_prod, reflIso_channel]
    apply State.ext
    rw [Channel.ofReferenceIsometry_prod_id_applyState_matrix]
    exact (V.rankOne_applyAmp y.amp).symm
  rw [hh]
  rfl

theorem extended_right (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F))) :
    (extended V y).marginalB = y.state.marginalB.marginalA := by
  rw [extended, group_left_right, apply_right]

def conditional (ρ : State (B × D)) := entropy ρ - entropy ρ.marginalB

theorem conditional_bits (ρ : State (B × D)) :
    conditional ρ = ρ.conditionalEntropy * Real.log 2 := by
  rw [conditional, State.conditionalEntropy_eq, sub_mul]
  rfl

theorem conditional_abs (ρ : State (B × D)) :
    |conditional ρ| ≤ Real.log (Fintype.card B) := by
  have hh := mul_le_mul_of_nonneg_right (abs_le.mpr
    ⟨ρ.conditionalEntropy_neg_log_card_left_le, ρ.conditionalEntropy_le_log_card_left⟩)
    (Real.log_pos one_lt_two).le
  rw [conditional_bits, abs_mul, abs_of_pos (Real.log_pos one_lt_two)]
  rwa [log2, div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne'] at hh

theorem blockObjective_conditional (V : ReferenceIsometry I (B × E)) (C : CMatrix I)
    (y : PureVector (I × (D × F))) :
    blockObjective V C y = conditional (extended (copyIso I) y) -
      conditional (extended V y) - charge C y.state.marginalA.matrix := by
  rw [blockObjective, conditional, conditional, extended_right, extended_right]
  change _ = jointEnt (copyIso I) y - _ - (jointEnt V y - _) - _
  rw [copy_jointEnt]
  ring

theorem extended_distance (V : ReferenceIsometry I (B × E)) (y z : PureVector (I × (D × F))) :
    (extended V y).normalizedTraceDistance (extended V z) ≤
      y.state.normalizedTraceDistance z.state := by
  rw [extended_eq, extended_eq]
  exact Channel.normalizedTraceDistance_applyState_le _ _ _

theorem extended_continuity (V : ReferenceIsometry I (B × E))
    (y z : PureVector (I × (D × F))) {t : ℝ}
    (ht : y.state.normalizedTraceDistance z.state ≤ t) :
    |conditional (extended V y) - conditional (extended V z)| ≤
      afwContinuityModulus (Fintype.card B) t * Real.log 2 := by
  rw [conditional_bits, conditional_bits, ← sub_mul, abs_mul, abs_of_pos (Real.log_pos one_lt_two)]
  exact mul_le_mul_of_nonneg_right
    (State.alickiFannesWinter_conditionalEntropy _ _ _ ((extended_distance V y z).trans ht))
    (Real.log_pos one_lt_two).le

end StrongAdditivity
