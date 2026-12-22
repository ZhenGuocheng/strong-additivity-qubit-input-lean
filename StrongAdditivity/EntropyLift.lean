import StrongAdditivity.EntropyBranches
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Continuity of the regularization at the origin -/

noncomputable section
namespace StrongAdditivity.Reflection
open Filter Topology Complex

theorem rot_norm {e : ℝ} {z : ℂ} (he : 0 ≤ e) (hz : 0 ≤ z.im) :
    ‖z‖ ≤ ‖(e : ℂ) - z * I‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm]
  simp [normSq_apply]
  nlinarith

theorem crude_bound (z : ℂ) :
    ‖z‖ * ‖log z‖ ≤ |‖z‖ * Real.log ‖z‖| + ‖z‖ * Real.pi := by
  have h := norm_le_abs_re_add_abs_im (log z)
  rw [log_re,log_im] at h
  rw [abs_mul,abs_of_nonneg (norm_nonneg _),← mul_add]
  exact mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl (abs_arg_le_pi z)))
    (norm_nonneg _)

theorem up_cont {α : Type} [TopologicalSpace α] {e : α → ℝ} {z : α → ℂ}
    (he : Continuous e) (hz : Continuous z) (hs : ∀ x, 0 ≤ e x) :
    ContinuousOn (fun x => up (e x) (z x)) {x | 0 ≤ (z x).im} := by
  let w := fun x => (e x : ℂ) - z x * I
  have hw : Continuous w := by unfold w; fun_prop
  apply ContinuousOn.sub _ (by fun_prop)
  intro a ha
  have h := rot_norm (hs a) ha
  by_cases h0 : w a = 0
  · have h1 : z a = 0 := norm_le_zero_iff.mp (h.trans (by change ‖w a‖ ≤ 0; simp [h0]))
    let b := fun x => ‖z x‖ * (|‖w x‖ * Real.log ‖w x‖| + ‖w x‖ * Real.pi)
    have hc : Continuous b := hz.norm.mul ((Real.continuous_mul_log.comp hw.norm).abs.add
      (hw.norm.mul continuous_const))
    change Tendsto (fun x => z x ^ 2 * log (w x)) _ (𝓝 (z a ^ 2 * log (w a)))
    rw [h1,zero_pow (by decide : 2 ≠ 0),zero_mul]
    have hd := hc.continuousWithinAt (x := a) (s := {x | 0 ≤ (z x).im})
    have hb : b a = 0 := by simp [b,h1]
    apply squeeze_zero_norm' _ (show Tendsto b _ (𝓝 0) from hb ▸ hd)
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [norm_mul,norm_pow,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (rot_norm (hs t) ht) (norm_nonneg _)).trans (crude_bound _))
      (norm_nonneg _)
  · have hmem : w a ∈ slitPlane := by
      have h2 : 0 ≤ (w a).re := by
        simp only [w,sub_re,ofReal_re,mul_re,I_re,I_im]
        change 0 ≤ (z a).im at ha
        linarith [hs a]
      rw [mem_slitPlane_iff]
      exact or_iff_not_imp_left.mpr fun h3 h4 => h0 (Complex.ext (by simp; linarith) (by simp [h4]))
    exact ((hz.pow 2).continuousAt.mul ((differentiableAt_log hmem).continuousAt.comp
      hw.continuousAt)).continuousWithinAt

theorem liftE_cont : Continuous (fun p : ℝ × ℂ => liftE |p.1| p.2) := by
  apply continuous_if_le continuous_const (Complex.continuous_im.comp continuous_snd)
  · exact Complex.continuous_re.comp_continuousOn
      (up_cont continuous_fst.abs continuous_snd fun _ => abs_nonneg _)
  · exact Complex.continuous_re.comp_continuousOn
      ((up_cont continuous_fst.abs continuous_snd.neg fun _ => abs_nonneg _).mono
        (fun p hp => by simpa using hp))
  · exact fun p h => up_real _ h.symm

theorem lift_cont (e : ℝ) (he : 0 ≤ e) : Continuous (liftE e) := by
  simpa only [Function.comp_def,abs_of_nonneg he] using
    liftE_cont.comp (continuous_const.prodMk continuous_id : Continuous (fun z : ℂ => (e,z)))

end StrongAdditivity.Reflection
