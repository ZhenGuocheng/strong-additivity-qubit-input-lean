import StrongAdditivity.EnvironmentDiameter
import StrongAdditivity.FilteredEntropy
import StrongAdditivity.UnfilteredEntropy
import StrongAdditivity.SecondNPT

/-! # Strong additivity in the two examples and separation from other criteria -/

noncomputable section
namespace StrongAdditivity.Qutrit
open QIT Matrix
open scoped ComplexOrder

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  [Nonempty C] [Nonempty D]

omit [Nonempty D] in
/-- Both examples satisfy the equality with every finite-dimensional partner. -/
theorem minimum_equalities (Ψ : Channel C D) :
    Smin (first.outputChannel.prod Ψ) = Smin first.outputChannel + Smin Ψ ∧
    Smin (second.outputChannel.prod Ψ) = Smin second.outputChannel + Smin Ψ :=
  ⟨corollary_two _ Ψ (Or.inl (Fintype.card_fin 2).le),
    corollary_two _ Ψ (Or.inr ((upperRank_image_top_iff second 2).mp second_upper))⟩

theorem communication_equalities (Ψ : Channel C D) :
    let Φ := first.outputChannel
    let Θ := second.outputChannel
    (chi (Φ.prod Ψ) = chi Φ + chi Ψ ∧ capacity Φ = chi Φ ∧
      capacity (Φ.prod Ψ) = chi Φ + capacity Ψ) ∧
    (chi (Θ.prod Ψ) = chi Θ + chi Ψ ∧ capacity Θ = chi Θ ∧
      capacity (Θ.prod Ψ) = chi Θ + capacity Ψ) :=
  ⟨corollary_five _ Ψ (Or.inl (Fintype.card_fin 2).le),
    corollary_five _ Ψ (Or.inr ((upperRank_image_top_iff second 2).mp second_upper))⟩

/-- Each of the four normalized Choi outputs is entangled. -/
theorem entangled_outputs :
    ¬ QIT.IsSeparable.{0,0,0} (choiOutput first.outputChannel) ∧
    ¬ QIT.IsSeparable.{0,0,0} (choiOutput (complement first).outputChannel) ∧
    ¬ QIT.IsSeparable.{0,0,0} (choiOutput second.outputChannel) ∧
    ¬ QIT.IsSeparable.{0,0,0} (choiOutput (complement second).outputChannel) :=
  ⟨(not_breaking_of_npt _ first_npt.1).1,(not_breaking_of_npt _ first_npt.2).1,
    (not_breaking_of_npt _ second_npt.1).1,(not_breaking_of_npt _ second_npt.2).1⟩

end StrongAdditivity.Qutrit
