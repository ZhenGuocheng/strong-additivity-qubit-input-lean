import StrongAdditivity.SingletCopies
import StrongAdditivity.PreparationRates
import QIT.Util.TensorPower

/-! # Canonical maximally entangled vectors and singlets as equivalent resources -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
variable {ρ : State (A × B)} {σ : State (C × D)}
variable {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]
    {ω : State (R × S)}

theorem LOCC.change_left {x : PureVector (A × B)} {y : PureVector (C × B)}
    (h : LOCC y ω) (he : y.state.marginalB = x.state.marginalB) : LOCC x ω := by
  rw [← certain.mix_const ω]
  refine .alice x certain (fun _ => y) _ ?_ (fun _ _ => h)
  rw [steers_iff,Law.mix_const,he]

theorem LOCC.change_right {x : PureVector (A × B)} {y : PureVector (A × D)}
    (h : LOCC y ω) (he : y.state.marginalA = x.state.marginalA) : LOCC x ω := by
  rw [← certain.mix_const ω]
  refine .bob x certain (fun _ => y) _ ?_ (fun _ _ => h)
  rw [steers_iff,Law.mix_const,swapKet_right,swapKet_right,he]

/-- A deterministic local change on each side converts the grouped
singlets to the canonical resource and conversely. -/
theorem singlet_iff (m : ℕ) (τ : State (A × B)) :
    LOCC (singlets m) τ ↔ LOCC (input m) τ := by
  let : Nonempty (TensorPower Bool m) := (singlets m).state.marginalB.nonempty
  have hc : Fintype.card (Fin (2^m)) = Fintype.card (TensorPower Bool m) := by
    rw [Fintype.card_fin,tensorPower_card,Fintype.card_bool]
  let e := Fintype.equivOfCardEq hc
  let z := PureVector.maximallyEntangled e
  have hr : (singlets m).state.marginalB = z.state.marginalB := by
    rw [singlets_right]
    exact (PureVector.maximallyEntangled_marginalB e).symm
  have hl : (input m).state.marginalA = z.state.marginalA := by
    rw [input,bell,PureVector.maximallyEntangled_marginalA]
    exact (PureVector.maximallyEntangled_marginalA e).symm
  exact ⟨fun h => (h.change_left hr).change_right hl.symm,
    fun h => (h.change_right hl).change_left hr.symm⟩

end Preparation

end StrongAdditivity
