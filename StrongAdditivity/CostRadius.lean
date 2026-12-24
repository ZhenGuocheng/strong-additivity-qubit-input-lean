import StrongAdditivity.CostNoise
import StrongAdditivity.CostEntropy

/-! # Sublinear entropy cost of quadratic replacement noise -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace MarginalCost
open Real Filter Topology
variable {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  {p c : ℝ}

def radius (d : ℕ) (p : ℝ) := p * (2 * log d + 1 - log p)

theorem bin_bound (h : p < 1) : binaryEntropy p * Real.log 2 ≤ p * (1-log p) := by
  have hq : 0 < 1-p := sub_pos.mpr h
  have hu := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hq)) hq.le
  rw [mul_sub, mul_inv_cancel₀ hq.ne'] at hu
  rw [log_inv] at hu
  rw [binaryEntropy,xlog2_eq_mul_log2,xlog2_eq_mul_log2,QIT.log2,QIT.log2,
      sub_mul,neg_mul,mul_assoc,mul_assoc,div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
      div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  linarith

theorem noise_increase (ρ : State A) (h : 0 ≤ p) (h' : p < 1) :
    Increase (noise ρ h h'.le) (radius (Fintype.card A) p) := by
  intro C _ _ ω
  rw [noise_ref]
  let τ := ρ.prod ω.marginalB
  have hb : (State.binaryMix p ω τ h h'.le).marginalB = ω.marginalB := by
    apply State.ext
    rw [State.marginalB_matrix, binary_matrix]
    change partialTraceA (((↑(1-p:ℝ)) : ℂ) • ω.matrix + (p:ℂ) • τ.matrix) = _
    rw [partialTraceA_add,partialTraceA_smul,partialTraceA_smul,← State.marginalB_matrix,
      ← State.marginalB_matrix, show τ.marginalB = ω.marginalB from prod_right _ _,
      ← add_smul,← Complex.ofReal_add,sub_add_cancel,Complex.ofReal_one,one_smul]
  have he := mul_le_mul_of_nonneg_right
    (State.conditionalEntropy_binaryMix_le p ω τ h h'.le) (Real.log_pos one_lt_two).le
  rw [add_mul,add_mul,mul_assoc,mul_assoc p,← conditional_bits,← conditional_bits,
    ← conditional_bits] at he
  have hi := mul_le_mul_of_nonneg_left (abs_le.mp (conditional_abs τ)).2 h
  have hj := mul_le_mul_of_nonneg_left (abs_le.mp (conditional_abs ω)).1 h
  rw [conditional,hb] at he
  change entropy (State.binaryMix p ω τ h h'.le) ≤ _
  unfold radius
  unfold conditional at he hi hj
  linarith only [he,hi,hj,bin_bound h']

theorem radius_limit (d : ℕ) (hc : 0 < c) :
    Tendsto (fun t : ℝ => 2 * radius d (c*t^2) / t) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hu : Tendsto (fun t : ℝ => t*log t) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.negMulLog,Function.comp_def] using (Real.continuous_negMulLog.tendsto 0).neg.comp ht
  have hv := ((ht.mul_const (2*log d+1-log c)).sub (hu.const_mul 2)).const_mul (2*c)
  simp only [zero_mul,mul_zero,sub_zero] at hv
  apply hv.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hpos : 0 < t := ht'
  rw [radius,log_mul hc.ne' (pow_ne_zero 2 hpos.ne'),log_pow]
  push_cast
  field_simp
  ring

end MarginalCost

end StrongAdditivity
