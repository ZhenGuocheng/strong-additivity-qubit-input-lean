import StrongAdditivity.Probe
import StrongAdditivity.ComparisonFormula
import StrongAdditivity.NegligibleSum

/-! # Summing the comparison over all components at a moving cutoff -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix Filter Topology

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} {K : I → Matrix B E ℂ}
    {C : CMatrix I} {w : u.Samples K C} {a : ℝ}

variable [Nonempty I]
namespace Probe
variable (v : w.Probe) (h : CycleData u K C a) (d : w.Cut)

omit [DecidableEq I] [DecidableEq E] [Nonempty I] in
theorem regularBudget : w.scale.Moderate (fun j => gramFactor I a (v.b j ^ 2)) := by
  simp only [gramFactor,div_eq_mul_inv]
  exact (DecayScale.Moderate.const w.scale ((Fintype.card I : ℝ)^2)).mul
    ((v.bound.pow 2).mul (DecayScale.Moderate.const w.scale a⁻¹))

theorem component_comparison (l : ℕ → Label I)
    (he : ∀ᶠ j in atTop, √(tupleMass (v.D j - v.T j)) ≤ d.rate j ^ 128) :
    ∃ Z : w.Tuples, Comparison (A := fun j => (w j).A) w.scale d.rate
      (fun j => gramFactor I a (v.b j ^ 2)) (fun j => u.component h.regular.orthogonal (l j))
      (fun j => (w j).Y) v.D v.T Z := by
  let S := fun j => u.component h.regular.orthogonal (l j)
  have hs (j : ℕ) := h.component (l j)
  have hg (j : ℕ) : ∃ Z, (S j).Fit (w j).Y (v.D j) (v.T j) Z (gramFactor I a (v.b j^2)) :=
    (v.actions j).fit (S := S j) h.regular.pos h.small (hs j).1 (hs j).2.1 (hs j).2.2
  choose Z hz using hg
  have hf : w.scale.Moderate (fun j => (S j).factor) := by
    apply (DecayScale.Moderate.const w.scale (variationFactor I B)).of_bound
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (S j).factor_nonneg]
    exact u.component_factor h.regular.orthogonal (l j)
  refine ⟨Z,d.pos,d.small,d.fast_rate,d.moderate_window,v.regularBudget,?_,hz,fun j =>
      (w j).upper,?_,?_,hf,?_,he⟩
  · intro j
    exact (pow_pos (v.actions j).pos 2).trans_le
      (gramFactor_ge I h.regular.pos h.small (sq_nonneg _))
  · apply (DecayScale.Moderate.const w.scale ((Fintype.card B : ℝ) + 2)).of_bound
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (u.component_dims h.regular.orthogonal (l j)).1
  · apply (DecayScale.Moderate.const w.scale ((Fintype.card E : ℝ) + 2)).of_bound
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast (u.component_dims h.regular.orthogonal (l j)).2
  · apply (v.bound.mul (hf.mul (w.moderate_mass.add
      (DecayScale.Moderate.const w.scale 1)).sqrt)).of_bound
    refine Eventually.of_forall fun j => ?_
    have _ : Nonempty (w j).A := nonempty_of_mass
      (by linarith [(w j).lower] : 0 < tupleMass (w j).Y)
    rw [abs_of_nonneg (HS_nonneg _)]
    exact (v.actions j).right_bound (S := S j) (hs j).1

theorem total_error (he : ∀ᶠ j in atTop, √(tupleMass (v.D j - v.T j)) ≤ d.rate j ^ 128) :
    w.scale.Fast (fun j =>
      u.sumGain h.regular.orthogonal (d.k j) (fun S =>
        S.area (w j).Y (v.D j) (d.rate j ^ 24) (window (d.rate j))) -
      u.sumGain h.regular.orthogonal (d.k j) (fun S =>
        S.model (w j).Y (v.D j) (v.T j) (window (d.rate j)))) := by
  have _ : ∀ j, Nonempty (w j).A := fun j =>
    nonempty_of_mass (by linarith [(w j).lower] : 0 < tupleMass (w j).Y)
  apply u.negligible_difference h.regular.orthogonal d.k
    (fun j S => S.area (w j).Y (v.D j) (d.rate j ^ 24) (window (d.rate j)))
    (fun j S => S.model (w j).Y (v.D j) (v.T j) (window (d.rate j)))
  intro l
  obtain ⟨_,hg⟩ := v.component_comparison h d l he
  exact hg.weighted_error

end Probe
end StrongAdditivity.Regulation.Samples
