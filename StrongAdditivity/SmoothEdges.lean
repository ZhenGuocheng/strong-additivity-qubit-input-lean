import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Smooth translated edges of the finite integration window -/

noncomputable section
namespace StrongAdditivity.IntegralProbe.Harmonic
open Set
open Filter Topology
open scoped Real

open Real

def edge₁ := deriv smoothTransition
def edge₂ := deriv edge₁

theorem edge_has (x : ℝ) : HasDerivAt smoothTransition (edge₁ x) x :=
  ((smoothTransition.contDiff (n := 2)).differentiable (by norm_num) x).hasDerivAt

theorem edge_smooth : ContDiff ℝ 1 edge₁ :=
  (smoothTransition.contDiff (n := 2)).deriv'

theorem edge_second (x : ℝ) : HasDerivAt edge₁ (edge₂ x) x :=
  (edge_smooth.differentiable (by norm_num) x).hasDerivAt

theorem edge_cont : Continuous edge₁ := edge_smooth.continuous

theorem edge₂_cont : Continuous edge₂ := edge_smooth.continuous_deriv le_rfl

theorem edge_eq {x : ℝ} (h : x ∉ Icc (0:ℝ) 1) : edge₁ x = 0 ∧ edge₂ x = 0 := by
  have hl : ∃ b, smoothTransition =ᶠ[𝓝 x] (fun _ => b) := by
    by_cases hl : x < 0
    · refine ⟨0,?_⟩
      filter_upwards [gt_mem_nhds hl] with y hy
      exact smoothTransition.zero_of_nonpos (mem_Iio.mp hy).le
    have hr : 1 < x := lt_of_not_ge fun hx => h ⟨le_of_not_gt hl,hx⟩
    refine ⟨1,?_⟩
    filter_upwards [lt_mem_nhds hr] with y hy
    exact smoothTransition.one_of_one_le (mem_Ioi.mp hy).le
  obtain ⟨b,hb⟩ := hl
  unfold edge₂ edge₁
  rw [hb.deriv_eq,hb.deriv.deriv_eq]
  simp

theorem edge_bounds : ∃ K : ℝ, 0 ≤ K ∧ ∀ x, ‖edge₁ x‖ ≤ K ∧ ‖edge₂ x‖ ≤ K := by
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image
    (show ContinuousOn (fun x => max ‖edge₁ x‖ ‖edge₂ x‖) (Icc (0:ℝ) 1) from
      (edge_cont.norm.max edge₂_cont.norm).continuousOn)
  refine ⟨max 0 K,le_max_left _ _,fun x => ?_⟩
  by_cases h : x ∈ Icc (0:ℝ) 1
  · exact max_le_iff.mp ((hK (mem_image_of_mem _ h)).trans (le_max_right _ _))
  obtain ⟨h₁,h₂⟩ := edge_eq h
  simp only [h₁,h₂,norm_zero,and_self]
  exact le_max_left _ _

end StrongAdditivity.IntegralProbe.Harmonic
