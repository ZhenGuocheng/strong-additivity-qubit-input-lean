import StrongAdditivity.AverageDerivative
import StrongAdditivity.SmoothTruncations
import StrongAdditivity.BorelPairings
import StrongAdditivity.TestBudget

/-! # The regularized maximization problems and their first variation -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {v : w.Probe} {d : Level w.scale} {F : ℕ → Average I} {M : ℕ → CMatrix I} {a : ℝ}

/-- A common sequence of regularizations with the original quadratic charges. -/
structure SmoothProblem (v : w.Probe) (d : Level w.scale) (F : ℕ → Average I)
    (M : ℕ → CMatrix I) (a : ℝ) : Prop extends SmoothTruncations (w := w) d F M where
  pos : 0 < a
  small : a ≤ 1
  compatible : NearActions v d
  linear : ∀ᶠ j in atTop, Functional (Active u B E a (d.rate j)) (F j)

namespace SmoothProblem
variable [Nonempty I] (h : SmoothProblem v d F M a)
include h

theorem logs (j : ℕ) :
    LogBounds (Active u B E a (d.rate j)) (w j).Y
      (ceilingFactor I B a (d.rate j) (w.scale.x j))
      (ceilingFactor I E (a/4) (d.rate j) (w.scale.x j)) :=
  active_logs B E h.pos h.small (d.pos j) (d.small j) (w.scale.pos j) (w.scale.small j)
    (w j).pos (w j).floor (w j).compare

omit [Nonempty I] in
theorem weighted {f : ℕ → ℝ} (hf : w.scale.Negligible (fun j => d.rate j^2) f) :
    w.scale.Fast (fun j => f j * mass (F j)) := by
  unfold DecayScale.Negligible at hf
  apply (hf.mul_mod h.weight).mono
  refine Eventually.of_forall fun j => ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_pos (d.pos _) _).ne']

theorem gradient {Z : w.Tuples} (hz : w.scale.Moderate fun j => tupleMass (Z j)) :
    w.scale.Fast fun j => firstForm (F j) (M j) (w j).Y (Z j) := by
  obtain ⟨b,_,hg⟩ := h.gap
  have hg₁ := (DecayScale.Moderate.const w.scale b).mul_fast
    (d.fast_rate.pow (by decide : 0 < 48))
  have hm : w.scale.Moderate fun j => (blockCost (M j) (Z j)).re :=
    ((h.size.mul hz.sqrt).mul hz.sqrt).of_bound (Eventually.of_forall fun j =>
      costPair_bound _ _ _)
  have hg₂ := (d.fast_rate.pow (by decide : 0 < 64)).mul_mod hm
  have hg₃ := h.weighted ((w.moderate_error hz).mul_negligible
    (DecayScale.Negligible.power_sq d.fast_rate (by decide : 3 ≤ 32)))
  apply ((hg₁.add hg₂).add hg₃).of_bound
  filter_upwards [h.linear,hg] with j hj he
  let _ : Nonempty (w j).A := nonempty_of_mass
    (by linarith [(w j).lower] : 0 < tupleMass (w j).Y)
  exact averaged_gradient_bound hj (h.dominated j) (h.herm j) (d.pos j) (d.small j) _ _ he

end SmoothProblem

theorem make_problem [DecidableEq E] [Nonempty I] {o : Ordering u} {c : ℝ}
    (v : w.Probe) (h : CycleData u K C a) (ha : a ≤ 1/2) (hm : Maximizing w o c) :
    ∃ d : Level w.scale, SmoothProblem v d (fun j => smoothed o h.regular.orthogonal (d.rate j))
      (fun j => adjustedCost o C c (d.rate j)) a := by
  obtain ⟨d,Y,hg⟩ := hm.exact_level v
  refine ⟨d,smooth_truncations h ha hm d hg,h.regular.pos,h.small,hg.compatible,?_⟩
  filter_upwards [d.fast_rate.tendsto.eventually (gt_mem_nhds
    (by norm_num : (0:ℝ) < 1/2))] with j hj
  apply smoothed_functional o h ha (d.pos j) (d.small j)
  exact (pow_le_of_le_one (d.pos j).le (d.small j) (by decide : 128 ≠ 0)).trans hj.le

end StrongAdditivity.IntegralProbe
