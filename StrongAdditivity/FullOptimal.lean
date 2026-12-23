import StrongAdditivity.FullLine
import StrongAdditivity.FullUpper
import StrongAdditivity.SmoothTruncations

/-! # The test vanishes after both perturbations and the cost cancel -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    (v : w.Probe) (d : Level w.scale)

variable {F : ℕ → Average I} {M : ℕ → CMatrix I}

theorem smooth_cost_closes (h : SmoothTruncations d F M) :
    w.scale.Fast fun j => 4*fullWindow (d.rate j)*(blockCost (M j) (v.D j)).re +
      2*costPair (M j) (w j).Y (fullLine v d j) := by
  have ht := DecayScale.Moderate.const w.scale 2
  apply ((ht.mul_fast (cost_error v h.size v.mQ)).add
    ((ht.mul (moderate_fullWindow d.moderate_window)).mul_fast (cost_error v h.size v.mD))).mono
  refine Eventually.of_forall fun j => ?_
  exact (congrArg abs (cost_direction (v.actions j) (h.linked j) (v.Q j) (fullWindow (d.rate j)))).le

theorem smooth_test_fast (h : SmoothTruncations d F M) {z : ℕ → ℝ}
    (hz : w.scale.Negligible (fun j => d.rate j ^ 2) z)
    (hn : ∀ᶠ j in atTop, 0 ≤ F j (smoothTrial v d j (z j)).test) :
    w.scale.Fast (fun j => F j (smoothTrial v d j (z j)).test) := by
  obtain ⟨b,hb,hg⟩ := h.gap
  have h₁ : w.scale.Fast fun j => z j * mass (F j) := by
    unfold DecayScale.Negligible at hz
    apply (hz.mul_mod h.weight).mono
    refine Eventually.of_forall fun j => ?_
    rw [← mul_assoc,div_mul_cancel₀ _ (pow_pos (d.pos _) _).ne']
  have h₂ := ((DecayScale.Moderate.const w.scale (8*b)).mul (moderate_fullWindow d.moderate_window)).mul_fast
    (d.fast_rate.pow (by decide : 0 < 32))
  have h₃ := (DecayScale.Moderate.const w.scale b).mul_fast
    (d.fast_rate.pow (by decide : 0 < 48))
  have hl := (moderate_line v d).sqrt
  have hm : w.scale.Moderate fun j => (blockCost (M j) (fullLine v d j)).re :=
    ((h.size.mul hl).mul hl).of_bound (Eventually.of_forall fun j => costPair_bound _ _ _)
  have h₄ := (d.fast_rate.pow (by decide : 0 < 64)).mul_mod hm
  apply ((((h₁.add h₂).add h₃).add h₄).add (smooth_cost_closes v d h)).of_bound
  filter_upwards [hg,hn] with j hj hj'
  rw [abs_of_nonneg hj']
  exact (smoothTrial v d j (z j)).full_upper (h.dominated j) (h.exact j) (h.herm j)
    (d.pos j) (d.small j) hb rfl rfl rfl hj

end StrongAdditivity.IntegralProbe
