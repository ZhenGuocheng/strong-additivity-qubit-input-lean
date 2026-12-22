import StrongAdditivity.RotatedLog

/-! # Uniform error at a zero eigenvalue after rescaling -/

noncomputable section
namespace StrongAdditivity.Reflection
open Filter Topology Complex

def logError (w : ℂ) : ℝ := ‖w‖^2 * (1 + |Real.log ‖w‖|)

theorem logError_nonneg (w : ℂ) : 0 ≤ logError w := by unfold logError; positivity

theorem logError_ge (w : ℂ) : ‖w‖^2 ≤ logError w := by
  unfold logError
  exact le_mul_of_one_le_right (by positivity) (by simp)

def center (z x : ℂ) := liftE 0 (z*x) - ((z*x)^2 * log (-I*z)).re

theorem center_bound (z x : ℂ) :
    |center z x| ≤ ‖z‖ ^ 2 * (‖x‖^2 * (|Real.log ‖x‖| + 2 * Real.pi)) := by
  by_cases hz : z = 0
  · simp [hz,center,liftE,up]
  by_cases hx : x = 0
  · simp [hx,center,liftE,up]
  have he : ∃ u : ℂ, ‖u‖ = ‖x‖ ∧
      liftE 0 (z*x) = ((z*x)^2 * log (-I*z*u)).re := by
    unfold liftE
    split
    · exact ⟨x,rfl,by rw [up_zero,← mul_assoc]⟩
    · exact ⟨-x,norm_neg _,by rw [up_zero,neg_sq,← mul_neg z x,← mul_assoc]⟩
  obtain ⟨u,hu,he⟩ := he
  have hl : ‖log (-I*z*u) - log (-I*z)‖ ≤ |Real.log ‖x‖| + 2 * Real.pi := by
    apply (norm_le_abs_re_add_abs_im _).trans
    rw [sub_re,log_re,log_re,norm_mul,hu,Real.log_mul
      (norm_ne_zero_iff.mpr (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz))
      (norm_ne_zero_iff.mpr hx),add_sub_cancel_left,sub_im,log_im,log_im]
    exact add_le_add le_rfl ((abs_sub _ _).trans (by
      rw [two_mul]; exact add_le_add (abs_arg_le_pi _) (abs_arg_le_pi _)))
  rw [center,he,← sub_re,← mul_sub]
  apply (abs_re_le_norm _).trans
  rw [norm_mul,norm_pow,norm_mul,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl (by positivity)) (by positivity)

theorem scaled_log_bound (K : ℝ) (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ w x : ℂ, ‖x‖ ≤ K * ‖w‖ →
      ‖x‖^2 * (|Real.log ‖x‖| + 2 * Real.pi) ≤ C * logError w := by
  obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := 0) (b := K)).exists_isMaxOn
    ⟨0,le_rfl,hk.le⟩ Real.continuous_mul_log.abs.continuousOn
  let b := |a * Real.log a|
  refine ⟨K * b + K^2 * (1 + 2*Real.pi),by unfold b; positivity,fun w x hx => ?_⟩
  by_cases ht : ‖w‖ = 0
  · rw [ht,mul_zero] at hx
    rw [le_antisymm hx (norm_nonneg _)]
    exact (by simp; exact mul_nonneg (by unfold b; positivity) (logError_nonneg _))
  by_cases hr : ‖x‖ = 0
  · rw [hr]
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul]
    exact mul_nonneg (by unfold b; positivity) (logError_nonneg _)
  let u := ‖x‖ / ‖w‖
  have hu : u ≤ K := (div_le_iff₀ (lt_of_le_of_ne (norm_nonneg w) (Ne.symm ht))).mpr hx
  have hp : 0 ≤ u := by unfold u; positivity
  have hb : |u * Real.log u| ≤ b := ha (show u ∈ Set.Icc 0 K from ⟨hp,hu⟩)
  rw [abs_mul,abs_of_nonneg hp] at hb
  have hd : ‖x‖ = u * ‖w‖ := (div_mul_cancel₀ _ ht).symm
  rw [hd,Real.log_mul (div_ne_zero hr ht) ht,mul_pow,logError]
  have hq : u^2 * (|Real.log u + Real.log ‖w‖| + 2 * Real.pi) ≤
      (K * b + K^2 * (1 + 2*Real.pi)) * (1 + |Real.log ‖w‖|) := by
    have hb' : 0 ≤ b := abs_nonneg _
    have h1 := mul_le_mul hu hb (by positivity) hk.le
    have h2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hu 2)
      (show 0 ≤ |Real.log ‖w‖| + 2 * Real.pi by positivity)
    have h3 := mul_le_mul_of_nonneg_left (abs_add_le (Real.log u) (Real.log ‖w‖)) (sq_nonneg u)
    linarith [mul_nonneg (show 0 ≤ K * b + K^2 * (2*Real.pi) by positivity)
      (abs_nonneg (Real.log ‖w‖)), sq_nonneg K]
  linarith [mul_le_mul_of_nonneg_right hq (sq_nonneg ‖w‖)]

theorem center_small (K : ℝ) (hk : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ w x z : ℂ, ‖x‖ ≤ K * ‖w‖ →
      |center z x| ≤ ‖z‖ ^ 2 * (C * logError w) := by
  obtain ⟨C,hc,h⟩ := scaled_log_bound K hk
  exact ⟨C,hc,fun w x z hx => (center_bound z x).trans
    (mul_le_mul_of_nonneg_left (h _ _ hx) (sq_nonneg _))⟩

end StrongAdditivity.Reflection
