import StrongAdditivity.OldVariation

/-! # Entropy of an eigenvalue with linear leading term -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

theorem scaled_linear {a c : ℝ} {f : ℝ → ℝ}
    (hf : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 ≤ s*a - f s ∧ s*a - f s ≤ s^2*c) :
    Tendsto (fun s => f s / s) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun s : ℝ => a-s*c) (𝓝[>] 0) (𝓝 a) := by
    simpa using! (tendsto_const_nhds (x := a)).sub (h.mul_const c)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,hf] with s hs he
    apply (le_div_iff₀ (show 0 < s from hs)).mpr
    linarith only [he.2]
  · filter_upwards [self_mem_nhdsWithin,hf] with s hs he
    apply (div_le_iff₀ (show 0 < s from hs)).mpr
    linarith only [he.1]

theorem scaled_phi {a : ℝ} {f : ℝ → ℝ}
    (hf : Tendsto (fun s => f s / s) (𝓝[>] (0:ℝ)) (𝓝 a)) :
    Tendsto (fun s => phi (f s) / (s * Real.log s)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have hp : Continuous phi := Real.continuous_mul_log
  have hr := (hp.continuousAt.tendsto.comp hf).div_atBot Real.tendsto_log_nhdsGT_zero
  rw [← add_zero a]
  refine (hf.add hr).congr' ?_
  filter_upwards [self_mem_nhdsWithin,Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot 0)] with s hs hl
  have hn : s ≠ 0 := (show 0 < s from hs).ne'
  have hm : Real.log s ≠ 0 := hl.ne
  have he := phi_mul s (f s / s)
  rw [mul_div_cancel₀ _ hn] at he
  change f s / s + phi (f s / s) / Real.log s = _
  rw [he,show phi s = s * Real.log s from rfl]
  field_simp

end StrongAdditivity.IntegralProbe
