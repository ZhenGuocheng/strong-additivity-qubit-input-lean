import StrongAdditivity.MixingBounds
import StrongAdditivity.CostMixture

/-! # Continuity from the two binary decompositions in Section S3 -/

noncomputable section
namespace StrongAdditivity.Paper
open QIT Matrix Filter Topology
open scoped MatrixOrder ComplexOrder

variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
  {p t : ℝ}

def hbin (p : ℝ) := binaryEntropy p * Real.log 2

theorem hbin_phi (p : ℝ) : hbin p = -phi (1-p) - phi p := by
  rw [hbin, binaryEntropy,xlog2_eq_mul_log2,xlog2_eq_mul_log2,QIT.log2,QIT.log2,
    sub_mul,neg_mul,mul_assoc,mul_assoc,div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne',
    div_mul_cancel₀ _ (Real.log_pos one_lt_two).ne']
  unfold phi
  ring

theorem binary_gap (ρ σ : State A) (hp : 0 ≤ p) (hu : p ≤ 1) :
    let gap := entropy (State.binaryMix p ρ σ hp hu) - ((1-p)*entropy ρ + p*entropy σ)
    0 ≤ gap ∧ gap ≤ hbin p := by
  let ω := State.binaryMix p ρ σ hp hu
  have eq : ω.matrix = (1-p) • ρ.matrix + p • σ.matrix :=
    MarginalCost.binary_matrix hp hu ρ σ
  have hl := sub_nonneg.mpr hu
  have hc := g_convex ρ.pos.nonneg σ.pos.nonneg hl hp (sub_add_cancel 1 p) eq
  rw [g_state,g_state,g_state] at hc
  have hm := (exact_mix (smul_nonneg hl ρ.pos.nonneg) (smul_nonneg hp σ.pos.nonneg)).1
  rw [mixGain,← eq,g_state,g_scaled_state,g_scaled_state] at hm
  change 0 ≤ entropy ω - _ ∧ entropy ω - _ ≤ hbin p
  rw [hbin_phi]
  constructor <;> linarith

theorem binary_conditional (ρ σ : State (A × D)) (hp : 0 ≤ p) (hu : p ≤ 1) :
    |conditional (State.binaryMix p ρ σ hp hu) -
      ((1-p)*conditional ρ + p*conditional σ)| ≤ hbin p := by
  have eq : (State.binaryMix p ρ σ hp hu).marginalB =
      State.binaryMix p ρ.marginalB σ.marginalB hp hu := by
    apply State.ext
    rw [State.marginalB_matrix, MarginalCost.binary_matrix, MarginalCost.binary_matrix]
    change partialTraceA (((↑(1-p:ℝ)) : ℂ) • ρ.matrix + (p:ℂ) • σ.matrix) = _
    rw [partialTraceA_add,partialTraceA_smul,partialTraceA_smul]
    rfl
  have h := binary_gap ρ σ hp hu
  have k := binary_gap ρ.marginalB σ.marginalB hp hu
  simp only [conditional,eq]
  rw [abs_le]
  constructor <;> linarith [h.1,h.2,k.1,k.2]

theorem common_state (ρ σ : State A) (hd : 0 < ρ.normalizedTraceDistance σ) :
    let d := ρ.normalizedTraceDistance σ
    let l := afw_binaryEntropy_argument_nonneg hd.le
    let u := afw_binaryEntropy_argument_le_one hd.le
    State.binaryMix (d/(1+d)) σ (ρ.traceDistancePosPartState σ hd) l u =
      State.binaryMix (d/(1+d)) ρ (ρ.traceDistanceNegPartState σ hd) l u := by
  let d := ρ.normalizedTraceDistance σ
  have h : 0 < 1+d := by unfold d; linarith
  have hs := State.sigma_add_normalizedTraceDistance_smul_traceDistancePosPartState_eq ρ σ hd
  change σ.matrix + d • (ρ.traceDistancePosPartState σ hd).matrix =
    ρ.matrix + d • (ρ.traceDistanceNegPartState σ hd).matrix at hs
  have he := congrArg (fun X : CMatrix A => (1+d)⁻¹ • X) hs
  simp only [smul_add,smul_smul,← div_eq_inv_mul] at he
  apply State.ext
  rw [MarginalCost.binary_matrix,MarginalCost.binary_matrix,
    show 1 - d/(1+d) = (1+d)⁻¹ by field_simp; ring]
  exact he

def continuityBound (d : ℕ) (t : ℝ) :=
  2*t*Real.log d + 2*(1+t)*hbin (t/(1+t))

theorem continuity_formula (d : ℕ) (t : ℝ) :
    continuityBound d t = (afwContinuityModulus d t + afwContinuityModulus 1 t) * Real.log 2 := by
  simp only [continuityBound,hbin,afwContinuityModulus,log2,Nat.cast_one,Real.log_one,zero_div]
  have hl := Real.log_pos one_lt_two
  field_simp
  ring

theorem continuity_mono (d : ℕ) (ht : 0 ≤ t) (hp : t ≤ p) :
    continuityBound d t ≤ continuityBound d p := by
  rw [continuity_formula,continuity_formula]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (afwContinuityModulus_mono_epsilon ht hp)
      (afwContinuityModulus_mono_epsilon ht hp)) (Real.log_pos one_lt_two).le

theorem continuity_limit (d : ℕ) :
    Tendsto (continuityBound d) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [show continuityBound d = _ from funext (continuity_formula d)]
  simpa only [zero_add,zero_mul] using ((tendsto_afwContinuityModulus_nhdsWithin_zero_right d).add
    (tendsto_afwContinuityModulus_nhdsWithin_zero_right 1)).mul_const (Real.log 2)

/-- The two errors are each bounded by the binary entropy. -/
theorem conditional_continuity (ρ σ : State (A × D)) :
    |conditional ρ - conditional σ| ≤
      continuityBound (Fintype.card A) (ρ.normalizedTraceDistance σ) := by
  rcases (State.normalizedTraceDistance_nonneg ρ σ).eq_or_lt with h|h
  · have eq := State.eq_of_normalizedTraceDistance_eq_zero (rho := ρ) (sigma := σ) h.symm
    rw [← h,eq]
    simp [continuityBound,hbin]
  let d := ρ.normalizedTraceDistance σ
  let p := d/(1+d)
  have hp : 0 ≤ p := afw_binaryEntropy_argument_nonneg h.le
  have hu : p ≤ 1 := afw_binaryEntropy_argument_le_one h.le
  let X := ρ.traceDistancePosPartState σ h
  let Y := ρ.traceDistanceNegPartState σ h
  have eq : State.binaryMix p σ X hp hu = State.binaryMix p ρ Y hp hu := common_state ρ σ h
  have h₁ := binary_conditional σ X hp hu
  rw [eq] at h₁
  have h₂ := binary_conditional ρ Y hp hu
  have h₃ : 0 < 1+d := by unfold d; linarith
  have hd : 0 ≤ d := h.le
  have hh : (1+d)*p = d := by unfold p; field_simp
  have hk : (1+d)*(1-p) = 1 := by rw [mul_sub,mul_one,hh]; ring
  have hs (u v : ℝ) : (1+d)*((1-p)*u+p*v) = u+d*v := by
    rw [mul_add,← mul_assoc,← mul_assoc,hk,hh,one_mul]
  have H₁ := mul_le_mul_of_nonneg_left h₁ h₃.le
  have H₂ := mul_le_mul_of_nonneg_left h₂ h₃.le
  have habs (z : ℝ) : (1+d)*|z| = |(1+d)*z| := by rw [abs_mul,abs_of_pos h₃]
  rw [habs, mul_sub, hs, abs_le] at H₁ H₂
  have hx := mul_le_mul_of_nonneg_left (conditional_abs X) hd
  have hy := mul_le_mul_of_nonneg_left (conditional_abs Y) hd
  change _ ≤ 2*d*Real.log (Fintype.card A) + 2*(1+d)*hbin p
  rw [abs_le]
  constructor <;> linarith only [H₁.1,H₁.2,H₂.1,H₂.2,hx,hy,
    mul_le_mul_of_nonneg_left (le_abs_self (conditional X)) hd,
    mul_le_mul_of_nonneg_left (le_abs_self (conditional Y)) hd,
    mul_le_mul_of_nonneg_left (neg_le_abs (conditional X)) hd,
    mul_le_mul_of_nonneg_left (neg_le_abs (conditional Y)) hd]

end StrongAdditivity.Paper
