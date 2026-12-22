import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! # A subharmonic extension of the scalar entropy integrand

On the upper half-plane we use the logarithm after rotation through a right angle.
The small linear correction makes the two regularized branches meet from below.
-/

noncomputable section
namespace StrongAdditivity.Reflection
open Filter Topology Complex

def up (e : ℝ) (z : ℂ) := z ^ 2 * log (e - z * I) - (e : ℂ) * z * I

def liftE (e : ℝ) (z : ℂ) : ℝ :=
  if 0 ≤ z.im then (up e z).re else (up e (-z)).re

theorem up_re (e : ℝ) (z : ℂ) :
    (up e z).re = (z.re ^ 2 - z.im ^ 2) * Real.log ‖(e : ℂ) - z * I‖ -
      2 * z.im * (z.re * arg (e - z * I)) + e * z.im := by
  simp only [up,sq,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,log_re,log_im]
  ring

theorem up_real (e : ℝ) {z : ℂ} (hz : z.im = 0) : (up e z).re = (up e (-z)).re := by
  have he : ‖(e : ℂ) - z * I‖ = ‖(e : ℂ) - -z * I‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm]
    simp [normSq_apply,hz]
  simp [up_re,hz,he]

theorem lift_neg (e : ℝ) (z : ℂ) : liftE e (-z) = liftE e z := by
  unfold liftE
  rw [neg_neg,neg_im]
  split_ifs with h g g
  · exact (up_real e (by linarith : z.im = 0)).symm
  · rfl
  · rfl
  · linarith

theorem branch_sign (e : ℝ) (z : ℂ) : z.re * arg (e - z * I) ≤ 0 := by
  rcases lt_trichotomy z.re 0 with h|h|h
  · exact mul_nonpos_of_nonpos_of_nonneg h.le (arg_nonneg_iff.mpr (by simp; linarith))
  · simp [h]
  · exact mul_nonpos_of_nonneg_of_nonpos h.le (arg_neg_iff.mpr (by simp [h])).le

theorem up_dominates {e : ℝ} {z : ℂ} (h : 0 ≤ z.im) (hz : 2 * z.im < e) :
    (up e (-z)).re ≤ (up e z).re := by
  let a := (e : ℂ) - z * I
  let b := (e : ℂ) - -z * I
  have hb : 0 < ‖b‖ := lt_of_lt_of_le
    (show 0 < b.re by simp [b]; linarith) (re_le_norm b)
  have ha : ‖b‖ ≤ ‖a‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm]
    simp [a,b,normSq_apply]
    nlinarith
  have hu : ‖a‖ ≤ 3 * ‖b‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),mul_pow,Complex.sq_norm,Complex.sq_norm]
    simp [a,b,normSq_apply]
    nlinarith [sq_nonneg z.re, mul_nonneg (show 0 ≤ e - 2*z.im by linarith)
      (show 0 ≤ 2*e - z.im by linarith)]
  have hp := Real.log_le_log hb ha
  have hn := Real.log_le_sub_one_of_pos (div_pos (hb.trans_le ha) hb)
  rw [Real.log_div (hb.trans_le ha).ne' hb.ne'] at hn
  have hw : Real.log ‖a‖ - Real.log ‖b‖ ≤ 2 :=
    hn.trans (by linarith [(div_le_iff₀ hb).mpr hu])
  have h1 := mul_nonneg (sq_nonneg z.re) (sub_nonneg.mpr hp)
  have h2 := mul_le_mul_of_nonneg_left hw (sq_nonneg z.im)
  have h3 := mul_le_mul_of_nonneg_left (branch_sign e z) h
  have h4 := mul_le_mul_of_nonneg_left (branch_sign e (-z)) h
  rw [up_re,up_re,neg_re,neg_im]
  rw [neg_re] at h4
  dsimp [a,b] at h1 h2
  linarith [mul_le_mul_of_nonneg_right hz.le h,sq_nonneg z.im]

end StrongAdditivity.Reflection
