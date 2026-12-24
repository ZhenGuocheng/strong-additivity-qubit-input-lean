import StrongAdditivity.LocalSteering

/-! # Finite local preparation with classical communication -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
/-- Finite interactive preparation from a pure input. Each announced outcome
selects a continuation. Only outcomes with positive probability need a continuation.
Unobserved local environments can be read and their outcomes forgotten. -/
inductive LOCC {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] :
    {X Y : Type} → [Fintype X] → [DecidableEq X] → [Fintype Y] → [DecidableEq Y] →
    PureVector (X × Y) → State (A × B) → Prop where
  | finish (x : PureVector (A × B)) : LOCC x x.state
  | alice {X Y Z I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
      (x : PureVector (X × Y)) (w : Law I) (y : I → PureVector (Z × Y))
      (τ : I → State (A × B)) (h : Steers x w y)
      (next : ∀ i, 0 < w i → LOCC (y i) (τ i)) : LOCC x (w.mix τ)
  | bob {X Y Z I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
      [Fintype Z] [DecidableEq Z] [Fintype I] [DecidableEq I]
      (x : PureVector (X × Y)) (w : Law I) (y : I → PureVector (X × Z))
      (τ : I → State (A × B)) (h : Steers (swapKet x) w (fun i => swapKet (y i)))
      (next : ∀ i, 0 < w i → LOCC (y i) (τ i)) : LOCC x (w.mix τ)

variable {I A B C D : Type} [Fintype I] [DecidableEq I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem LOCC.randomize (x : PureVector (C × D)) (w : Law I)
    (τ : I → State (A × B)) (h : ∀ i, 0 < w i → LOCC x (τ i)) :
    LOCC x (w.mix τ) :=
  .alice x w (fun _ => x) τ ((steers_iff ..).mpr (w.mix_const _)) h

def certain : Law Unit := ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩

theorem LOCC.onRight (x : PureVector (A × C)) (z : PureVector (A × B))
    (h : z.state.marginalA = x.state.marginalA) : LOCC x z.state := by
  rw [← certain.mix_const z.state]
  refine .bob x certain (fun _ => z) _ ?_ (fun _ _ => .finish z)
  rw [steers_iff,Law.mix_const,swapKet_right,swapKet_right,h]

end Preparation

end StrongAdditivity
