import StrongAdditivity.QutritNoise

/-! # Failure of the full-input small-diameter hypothesis -/

noncomputable section
namespace StrongAdditivity.Qutrit
open QIT Matrix
open scoped ComplexOrder

variable {A E : Type} [Fintype A] [DecidableEq A] [Fintype E] [DecidableEq E]

/-- Full trace norm, with no factor of one half. -/
def environmentDiameter (Ψ : Channel A E) : ℝ :=
  ⨆ p : State A × State A,
    traceNorm ((Ψ.applyState p.1).matrix - (Ψ.applyState p.2).matrix)

theorem norm_le_diameter (Ψ : Channel A E) (ρ σ : State A) :
    traceNorm ((Ψ.applyState ρ).matrix - (Ψ.applyState σ).matrix) ≤ environmentDiameter Ψ := by
  apply le_ciSup (f := fun p : State A × State A =>
    traceNorm ((Ψ.applyState p.1).matrix - (Ψ.applyState p.2).matrix)) _ (ρ,σ)
  refine ⟨2,?_⟩
  rintro _ ⟨⟨τ,ζ⟩,rfl⟩
  change traceNorm ((Ψ.applyState τ).matrix - (Ψ.applyState ζ).matrix) ≤ 2
  rw [sub_eq_add_neg]
  refine (traceNorm_add_le _ _).trans ?_
  rw [traceNorm_neg,traceNorm_posSemidef_eq_trace_re _ (Ψ.applyState τ).pos,
    traceNorm_posSemidef_eq_trace_re _ (Ψ.applyState ζ).pos,
    State.trace_re_eq_one,State.trace_re_eq_one]
  norm_num

theorem first_diameter :
    (1 + Real.sqrt 5) / 3 ≤ environmentDiameter (complement first).outputChannel :=
  first_distance.ge.trans (norm_le_diameter _ _ _)

theorem second_diameter :
    9/5 ≤ environmentDiameter (complement second).outputChannel :=
  second_distance.ge.trans (norm_le_diameter _ _ _)

theorem noise_exclusion (a : ℝ) (ha : 0 < a) (r : ℕ) (hr : 2 ≤ r) :
    Real.exp (-a * r) < 1 ∧
    1 < environmentDiameter (complement first).outputChannel ∧
    1 < environmentDiameter (complement second).outputChannel := by
  have hp : (0:ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  exact ⟨Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos ha) hp),
    lt_of_lt_of_le (by linarith [sqrt_five_gt_two]) first_diameter,
    lt_of_lt_of_le (by norm_num) second_diameter⟩

end StrongAdditivity.Qutrit
