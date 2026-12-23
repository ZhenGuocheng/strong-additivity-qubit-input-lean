import StrongAdditivity.TrialUpper
import StrongAdditivity.TestSlack

/-! # Rapid decay of the integrated test at a variable cutoff -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    (v : w.Probe) (d : w.Cut)

/-- A family of truncated variational problems, including the quadratic normalization. -/
structure Truncations (F : ℕ → Average I) (M : ℕ → CMatrix I) : Prop where
  exact : ∀ j, Exact (F j)
  dominated : ∀ j, Dominated (F j) (M j)
  herm : ∀ j, (M j).IsHermitian
  linked : ∀ j, LinkedCost u.row u.col (M j)
  size : w.scale.Moderate fun j => costSize (M j)
  weight : w.scale.Moderate fun j => d.rate j ^ 2 * mass (F j)
  gap : ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ j in atTop,
    (blockCost (M j) (w j).Y).re - value (F j) (w j).Y ≤ b * d.rate j ^ 62

variable {F : ℕ → Average I} {M : ℕ → CMatrix I}

omit [DecidableEq I] in
theorem cost_error (hm : w.scale.Moderate fun j => costSize (M j))
    {Z : w.Tuples} (hz : w.scale.Moderate fun j => tupleMass (Z j)) :
    w.scale.Fast (fun j => costPair (M j) (v.D j - v.T j) (Z j)) :=
  ((hm.mul_fast v.error).mul_mod hz.sqrt).of_bound
    (Eventually.of_forall fun j => costPair_bound (M j) (v.D j - v.T j) (Z j))

theorem cost_closes (h : Truncations d F M) :
    w.scale.Fast fun j => 4*window (d.rate j)*(blockCost (M j) (v.D j)).re +
      2*costPair (M j) (w j).Y (line v d j) := by
  have ht := DecayScale.Moderate.const w.scale 2
  apply ((ht.mul_fast (cost_error v h.size v.mQ)).add
    ((ht.mul d.moderate_window).mul_fast (cost_error v h.size v.mD))).mono
  refine Eventually.of_forall fun j => ?_
  exact (congrArg abs (cost_direction (v.actions j) (h.linked j) (v.Q j) (window (d.rate j)))).le

theorem test_fast (h : Truncations d F M) {z : ℕ → ℝ}
    (hz : w.scale.Negligible (fun j => d.rate j ^ 2) z)
    (hn : ∀ᶠ j in atTop, 0 ≤ F j (trial v d j (z j)).test) :
    w.scale.Fast (fun j => F j (trial v d j (z j)).test) := by
  obtain ⟨b,hb,hg⟩ := h.gap
  have h₁ : w.scale.Fast fun j => z j * mass (F j) := by
    unfold DecayScale.Negligible at hz
    apply (hz.mul_mod h.weight).mono
    refine Eventually.of_forall fun j => ?_
    rw [← mul_assoc,div_mul_cancel₀ _ (pow_pos (d.pos _) _).ne']
  have h₂ := ((DecayScale.Moderate.const w.scale (8*b)).mul d.moderate_window).mul_fast
    (d.fast_rate.pow (by decide : 0 < 8))
  have h₃ := (DecayScale.Moderate.const w.scale b).mul_fast
    (d.fast_rate.pow (by decide : 0 < 38))
  have hl := (mLine v d).sqrt
  have hm : w.scale.Moderate fun j => (blockCost (M j) (line v d j)).re :=
    ((h.size.mul hl).mul hl).of_bound (Eventually.of_forall fun j => costPair_bound _ _ _)
  have h₄ := (d.fast_rate.pow (by decide : 0 < 24)).mul_mod hm
  apply ((((h₁.add h₂).add h₃).add h₄).add (cost_closes v d h)).of_bound
  filter_upwards [hg,hn] with j hj hj'
  rw [abs_of_nonneg hj']
  exact (trial v d j (z j)).upper (h.dominated j) (h.exact j) (h.herm j)
    (d.pos j) (d.small j) hb rfl rfl rfl hj

end StrongAdditivity.IntegralProbe
