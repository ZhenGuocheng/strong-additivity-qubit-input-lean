import StrongAdditivity.AverageDerivative

/-! # Differentiating the first variation through the continuous average -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation

variable {I B E A : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    [Fintype A] [DecidableEq A] {u : Regulation I} {a p : ℝ} {F : Average I}
    [Nonempty I] [Nonempty A] (h : Functional (Active u B E a p) F)

include h

theorem average_quotient (Y Z : I → CMatrix A) {t : ℝ} (ht : t ≠ 0) (ht' : |t| ≤ 1) :
    |(value F (stepBlocks Y Z t) - value F Y) / t - F (fun S => S.vel Y Z)| ≤
      gainError B Y Z * √|t| * mass F := by
  rcases lt_or_gt_of_ne ht with h₁|h₁
  · rw [abs_of_neg h₁] at ht' ⊢
    have hh := average_taylor h Y ((-1 : ℝ) • Z) (neg_pos.mpr h₁) ht'
    have he : stepBlocks Y ((-1 : ℝ) • Z) (-t) = stepBlocks Y Z t := by
      simp [stepBlocks]
    have hv : (fun S : GainMap I => S.vel Y ((-1 : ℝ) • Z)) =
        fun S => (-1 : ℝ) * S.vel Y Z := by
      funext S
      rw [GainMap.vel,GainMap.vel,gainVelocity,gainVelocity,combine_smul,ip_smul]
      ring
    have hm : gainError B Y ((-1 : ℝ) • Z) = gainError B Y Z := by
      rw [gainError,gainError,tupleMass_scale]
      norm_num
    rw [he,hv,h.scale,hm,div_neg,neg_one_mul,neg_sub_neg,abs_sub_comm] at hh
    exact hh
  · rw [abs_of_pos h₁] at ht' ⊢
    exact average_taylor h Y Z h₁ ht'

theorem average_derivative (Y Z : I → CMatrix A) :
    HasDerivAt (fun t => value F (stepBlocks Y Z t)) (F (fun S => S.vel Y Z)) 0 := by
  rw [hasDerivAt_iff_tendsto_slope,Metric.tendsto_nhds]
  intro ε hε
  have hk : Tendsto (fun t : ℝ => gainError B Y Z * √|t| * mass F) (𝓝[≠] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ => gainError B Y Z * √|t| * mass F) 0 := by fun_prop
    simpa using hc.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  have hu : ∀ᶠ t : ℝ in 𝓝[≠] 0, |t| < 1 :=
    ((show ContinuousAt (fun t : ℝ => |t|) 0 by fun_prop).continuousWithinAt
      (s := {0}ᶜ)).tendsto.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hu,hk.eventually (gt_mem_nhds hε)] with t ht ht' he
  rw [Real.dist_eq,slope_def_field,sub_zero]
  simp only [show stepBlocks Y Z 0 = Y by simp [stepBlocks]]
  exact lt_of_le_of_lt (average_quotient h Y Z ht ht'.le) he

end StrongAdditivity.IntegralProbe
