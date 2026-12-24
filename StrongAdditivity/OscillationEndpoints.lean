import StrongAdditivity.TruncatedGap

/-! # The two endpoint estimates for the logarithmic gap in Section S6 -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Real Filter Topology

theorem oscillation_integral_pos {v : ℝ} (hv : v ≠ 0) :
    0 < ∫ t in (-1:ℝ)..1, oscillation v t := by
  have hp : 0 < min 1 (v^2) := lt_min zero_lt_one (sq_pos_of_ne_zero hv)
  linarith only [hp,truncated_gap v]

theorem oscillation_quadratic_error {v : ℝ} (hv : v ≠ 0) (h : |v| ≤ 1) :
    |(∫ t in (-1:ℝ)..1, oscillation v t) / v^2 - 2/3| ≤ |v|^2/25 := by
  rw [integral_oscillation,sinc_of_ne_zero hv]
  have he : 4 * (1-sin v/v) / v^2 - 2/3 = -4 * (sin v - (v-v^3/6)) / v^3 := by
    field_simp
    ring
  rw [he,abs_div,abs_mul,abs_neg,abs_pow,div_le_iff₀ (pow_pos (abs_pos.mpr hv) _),
    abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [Real.sin_bound h]

theorem oscillation_at_zero :
    Tendsto (fun v : ℝ => (∫ t in (-1:ℝ)..1, oscillation v t) / v^2)
      (𝓝[≠] 0) (𝓝 (2/3)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht : Tendsto (fun v : ℝ => |v|^2 / 25) (𝓝[≠] 0) (𝓝 0) := by
    have h : ContinuousAt (fun v : ℝ => |v|^2 / 25) 0 := by fun_prop
    simpa using h.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  have hu : ∀ᶠ v : ℝ in 𝓝[≠] 0, |v| < 1 :=
    ((show ContinuousAt (fun v : ℝ => |v|) 0 by fun_prop).continuousWithinAt
      (s := {0}ᶜ)).tendsto.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hu,ht.eventually (gt_mem_nhds hε)] with v hv h₁ h₂
  rw [Real.dist_eq]
  exact (oscillation_quadratic_error hv h₁.le).trans_lt h₂

theorem oscillation_at_infinity {T : Type*} {l : Filter T} {f : T → ℝ}
    (h : Tendsto (fun i => |f i|) l atTop) :
    Tendsto (fun i => ∫ t in (-1:ℝ)..1, oscillation (f i) t) l (𝓝 4) := by
  have hs : Tendsto (fun i => sinc (f i)) l (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h.eventually (eventually_gt_atTop 0),
      h.inv_tendsto_atTop.eventually (gt_mem_nhds hε)] with i hi ht
    rw [Real.dist_eq,sub_zero,sinc_of_ne_zero (abs_pos.mp hi),abs_div]
    exact (div_le_div_of_nonneg_right (abs_sin_le_one _) hi.le).trans_lt (by rwa [one_div])
  simp_rw [integral_oscillation]
  simpa using (hs.const_sub 1).const_mul 4

end StrongAdditivity
