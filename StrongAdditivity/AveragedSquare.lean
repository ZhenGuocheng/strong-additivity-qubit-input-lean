import StrongAdditivity.SecondMomentBound
import StrongAdditivity.StationNorm

/-! # The vanishing squared residual from stationarity and the second moment -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {v : w.Probe} {d : Level w.scale} {F : ℕ → Average I} {M : ℕ → CMatrix I} {a : ℝ}
    [Nonempty I] (h : SmoothProblem v d F M a)
include h

namespace SmoothProblem

theorem active_directions : ∀ᶠ j in atTop,
    Directions (Active u B E a (d.rate j)) (w j).Y (v.D j) (v.T j)
      (gramFactor I a (v.b j^2)) (d.rate j) := by
  filter_upwards [h.compatible] with j hj
  exact directions B E h.pos h.small (d.pos j) (d.small j) (v.actions j) (w j).upper hj

omit h [Nonempty I] [DecidableEq I] in
theorem moderate_factor (v : w.Probe) (a : ℝ) : w.scale.Moderate fun j => gramFactor I a (v.b j^2) := by
  simp only [gramFactor,div_eq_mul_inv]
  exact (DecayScale.Moderate.const w.scale ((Fintype.card I : ℝ)^2)).mul
    ((v.bound.pow 2).mul (DecayScale.Moderate.const w.scale a⁻¹))

omit [Nonempty I] in
theorem coefficient_small (b : ℝ) :
    w.scale.Fast fun j => secondError (d.rate j) (gramFactor I a (v.b j^2)) b (mass (F j)) := by
  have h₁ := (DecayScale.Moderate.const w.scale (2*b)).mul_fast
    (d.fast_rate.pow (by decide : 0 < 32))
  have h₂ := h.weighted (((DecayScale.Moderate.const w.scale 2).mul ((moderate_factor v a).pow 2)).mul_negligible
    (DecayScale.Negligible.power_sq d.fast_rate (by decide : 3 ≤ 48)))
  exact h₁.add h₂

omit [Nonempty I] in
theorem tail_small :
    w.scale.Fast fun j => tailError I (d.rate j) (gramFactor I a (v.b j^2)) (mass (F j)) := by
  have ht := (DecayScale.Moderate.const w.scale 24).mul_negligible
    (DecayScale.Negligible.power_sq d.fast_rate (by decide : 3 ≤ 4))
  have hm := (DecayScale.Moderate.const w.scale (2*(Fintype.card I : ℝ))).add
    ((DecayScale.Moderate.const w.scale 28).mul (moderate_factor v a))
  exact h.weighted (ht.mul hm)

theorem omega_linear :
    w.scale.Fast fun j => integralOmega (F j) (w j).Y (v.D j) id := by
  apply h.first_moment.neg.mono
  filter_upwards [h.active_directions,h.linear] with j hd hj
  rw [hd.omega_first hj (h.logs j)]

theorem omega_lower :
    ∃ e, w.scale.Fast e ∧ ∀ᶠ j in atTop,
      -(e j) ≤ -(F j (fun S => hsSq (S.residual (w j).Y (v.D j))) +
        2 * F j (fun S => ip (combine S.K (v.Q j)) (S.residual (w j).Y (v.D j))))/2 := by
  obtain ⟨b,hb,hg⟩ := h.gap
  have hu := moderate_fullWindow d.moderate_window
  have hd := ((DecayScale.Moderate.const w.scale 2).mul hu).mul_fast
    ((h.coefficient_small b).add h.first_pair)
  refine ⟨_,(hd.add h.tail_small).add (hu.mul_fast h.first_moment.neg),?_⟩
  filter_upwards [h.active_directions,h.linear,hg] with j hs hj ht
  have hm := hs.second_moment_lower hj (h.logs j) (h.exact j) (h.dominated j) hb ht
  rw [hs.first_integral hj (h.logs j),hs.second_integral hj (h.logs j)] at hm
  exact hm

/-- The integral of the squared residual on the entire regularized family. -/
theorem residual_small :
    w.scale.Fast fun j => F j (fun S => hsSq (S.residual (w j).Y (v.D j))) := by
  obtain ⟨e,he,hl⟩ := h.omega_lower
  apply ((DecayScale.Moderate.const w.scale 2).mul_fast (he.sub h.cross_moment)).of_bound
  filter_upwards [hl,h.linear] with j ht hj
  have h₀ := hj.mono (Test.const _ 0) ((h.logs j).square_test (v.D j))
    (fun _ _ => hsSq_nonneg _)
  rw [hj.const,zero_mul] at h₀
  rw [abs_of_nonneg h₀]
  linarith only [ht]

end SmoothProblem

end StrongAdditivity.IntegralProbe
