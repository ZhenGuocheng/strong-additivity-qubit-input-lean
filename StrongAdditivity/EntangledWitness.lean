import StrongAdditivity.Witness
import QIT.Entanglement.Separable

/-! # The entangled pure witness in the introduction -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

theorem minimum_on_separable (Φ : Channel A B) (Ψ : Channel C D)
    {τ : State (A × C)} (h : QIT.IsSeparable.{0,0,0} τ) :
    Smin Φ + Smin Ψ ≤ entropy ((Φ.prod Ψ).applyState τ) := by
  induction h with
  | product ρ σ =>
    rw [Channel.applyState_prod,entropy_prod]
    exact add_le_add (Smin_le Φ ρ) (Smin_le Ψ σ)
  | averageState E _ ih =>
    let w : Law _ := ⟨fun i => (E.probs i : ℝ),E.prob_nonneg,by
      rw [← NNReal.coe_sum,E.weights_sum,NNReal.coe_one]⟩
    refine le_trans ?_ (mean_output_le (Φ.prod Ψ) w E.states)
    exact (w.mean_const _).symm.trans_le
      (w.mean_mono (g := fun i => entropy ((Φ.prod Ψ).applyState (E.states i))) fun i _ => ih i)

theorem Violation.entangled {Φ : Channel A B} {Ψ : Channel C D} {τ : State (A × C)}
    (h : Violation Φ Ψ τ) : ¬ QIT.IsSeparable.{0,0,0} τ :=
  fun hs => h.not_ge (minimum_on_separable Φ Ψ hs)

theorem failure_iff_entangled [Nonempty A] [Nonempty C] (Φ : Channel A B) (Ψ : Channel C D) :
    Smin (Φ.prod Ψ) ≠ Smin Φ + Smin Ψ ↔
      ∃ z : PureVector (A × C), ¬ QIT.IsSeparable.{0,0,0} z.state ∧ Violation Φ Ψ z.state := by
  rw [failure_iff]
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,Violation.entangled (Φ := Φ) (Ψ := Ψ) hz,hz⟩
  · rintro ⟨z,_,hz⟩
    exact ⟨z,hz⟩

end StrongAdditivity
