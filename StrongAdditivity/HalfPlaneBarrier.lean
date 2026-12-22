import StrongAdditivity.EntropyLift
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

/-! # A logarithmic barrier and the Poisson kernel -/

noncomputable section
namespace StrongAdditivity.Reflection
open Filter Topology Complex

def shield (z : ℂ) := log (1 - z * I)^2 + (Real.pi : ℂ)^2

def spike (t c z : ℂ) := c * I / (z - t)

theorem diff_shield {z : ℂ} (h : 0 ≤ z.im) : DifferentiableAt ℂ shield z := by
  have hs : 1 - z * I ∈ slitPlane := Or.inl (by simp; linarith)
  have ht := (differentiableAt_log hs).comp z
    (show DifferentiableAt ℂ (fun x => 1 - x * I) z by fun_prop)
  exact (ht.pow 2).add (differentiableAt_const _)

theorem shield_bound (z : ℂ) :
    Real.log ‖1 - z*I‖ ^ 2 ≤ (shield z).re := by
  simp only [shield,add_re,sq,mul_re,ofReal_re,ofReal_im,log_re,log_im]
  linarith [sq_le_sq.mpr (show |arg (1 - z*I)| ≤ |Real.pi| by
    rw [abs_of_pos Real.pi_pos]; exact abs_arg_le_pi _)]

theorem shield_big {z : ℂ} (hz : 0 ≤ z.im) (hn : 1 ≤ ‖z‖) :
    Real.log ‖z‖ ^ 2 ≤ (shield z).re := by
  have h := rot_norm (e := 1) (by norm_num) hz
  rw [ofReal_one] at h
  exact (pow_le_pow_left₀ (Real.log_nonneg hn)
    (Real.log_le_log (by linarith) h) 2).trans (shield_bound _)

theorem spike_re (t c : ℝ) (z : ℂ) :
    (spike t c z).re = c * z.im / ‖z-t‖^2 := by
  simp [spike,div_re,Complex.sq_norm]

theorem spike_le {t z : ℂ} {r c : ℝ} (hc : 0 < c) (hr : 0 < r) (h : r ≤ ‖z-t‖) :
    (spike t c z).re ≤ c / r := by
  apply (re_le_norm _).trans
  rw [spike,norm_div,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs,abs_of_pos hc]
  exact div_le_div_of_nonneg_left hc.le hr h

theorem outer_limit (K M : ℝ) (hk : 0 ≤ K) (hm : 0 ≤ M)
    {d : ℝ} (hd : 0 < d) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, 0 ≤ z.im → R ≤ ‖z‖ →
      K * (1 + |Real.log ‖z‖|) + M ≤ d * (shield z).re := by
  let s := 1 + (2*K+M)/d
  have hs : 1 ≤ s := le_add_of_nonneg_right (by positivity)
  refine ⟨Real.exp s,Real.exp_pos _,fun z hz hn => ?_⟩
  have hn' : 1 ≤ ‖z‖ := le_trans (Real.one_le_exp_iff.mpr (by linarith : 0 ≤ s)) hn
  have hu : s ≤ Real.log ‖z‖ := (Real.le_log_iff_exp_le (by linarith)).mpr hn
  have hu' : 1 ≤ Real.log ‖z‖ := hs.trans hu
  rw [abs_of_nonneg (Real.log_nonneg hn')]
  apply le_trans _ (mul_le_mul_of_nonneg_left (shield_big hz hn') hd.le)
  have ht := (div_le_iff₀ hd).mp (show (2*K+M)/d ≤ Real.log ‖z‖ by unfold s at hu; linarith)
  linarith [mul_le_mul_of_nonneg_right ht (Real.log_nonneg hn'),
    mul_le_mul_of_nonneg_left hu' hk, mul_le_mul_of_nonneg_left hu' hm]

end StrongAdditivity.Reflection
