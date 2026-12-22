import StrongAdditivity.ModelCost
import StrongAdditivity.ProbeStationary
import StrongAdditivity.AreaUpper

/-! # Rapid decay of the sum of squared logarithmic residuals -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix Filter Topology

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} {K : I → Matrix B E ℂ}
    {C : CMatrix I} {w : u.Samples K C} {a : ℝ}

namespace Probe
variable [Nonempty I] (v : w.Probe) (h : CycleData u K C a) (hu : u.Separated) (ho : w.Optimal) (d : w.Cut)

def jumpSum (j : ℕ) := u.sumGain h.regular.orthogonal (d.k j)
  (fun S => hsSq (S.jump (w j).Y (v.D j) (v.T j)))

def quadraticCost (j : ℕ) :=
  (blockCost (u.shifted C (u.optimum K C) (d.k j)) (v.D j)).re

def modelSum (j : ℕ) := u.sumGain h.regular.orthogonal (d.k j)
  (fun S => S.model (w j).Y (v.D j) (v.T j) (window (d.rate j)))

omit [Nonempty I] in
theorem jump_nonneg (j : ℕ) : 0 ≤ v.jumpSum h d j :=
  Finset.sum_nonneg fun l _ => mul_nonneg (u.weight_pos l).le (hsSq_nonneg _)

include hu ho

theorem cancellation :
    w.scale.Fast (fun j => 2 * v.modelSum h d j - v.jumpSum h d j -
      4 * window (d.rate j) * v.quadraticCost d j) := by
  have h₁ := (v.col_error h hu ho d v.Q v.mQ).sub (v.row_error h hu ho d v.Q v.mQ)
  have h₂ := d.moderate_window.mul_fast
    ((v.col_error h hu ho d v.D v.mD).add (v.row_error h hu ho d v.D v.mD))
  have hm := DecayScale.Moderate.const w.scale 2
  have h₃ := hm.mul_fast (v.cost_error d v.Q v.mQ)
  have h₄ := (hm.mul d.moderate_window).mul_fast (v.cost_error d v.D v.mD)
  apply (((h₁.add h₂).add h₃).add h₄).mono
  refine Eventually.of_forall fun j => ?_
  exact le_of_eq (congrArg abs (model_cost h (v.actions j) (d.k j) (window (d.rate j))))

theorem fast_sum (he : ∀ᶠ j in atTop, √(tupleMass (v.D j - v.T j)) ≤ d.rate j ^ 128) :
    w.scale.Fast (v.jumpSum h d) := by
  let a := 1 + 4*u.ε*u.penaltyFactor
  have ha : 0 ≤ a := by
    have := u.pos
    have := u.penaltyFactor_pos
    unfold a
    positivity
  have h₁ := ((DecayScale.Moderate.const w.scale (8*a)).mul d.moderate_window).mul_fast
    (d.fast_rate.pow (by decide : 0 < 9))
  have h₂ := (DecayScale.Moderate.const w.scale 2).mul_fast (v.total_error h d he)
  apply ((h₁.sub h₂).sub (v.cancellation h hu ho d)).of_bound
  refine Eventually.of_forall fun j => ?_
  have ht := u.area_upper h.regular.orthogonal h.herm (d.k j) (w j).Y (v.D j)
    (d.pos j) (d.small j) ha (w.gap_power ho hu (d.le j))
  rw [abs_of_nonneg (v.jump_nonneg h d j)]
  unfold modelSum quadraticCost
  linarith only [ht]

end Probe
end StrongAdditivity.Regulation.Samples
