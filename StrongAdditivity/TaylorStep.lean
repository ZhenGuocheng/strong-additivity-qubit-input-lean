import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic

/-! # Recovering a first derivative from two values and a curvature bound -/

noncomputable section
namespace StrongAdditivity

open Set

theorem taylor_step {f v w : ℝ → ℂ} {B d : ℝ}
    (hf : ∀ x, HasDerivAt f (v x) x) (hv : ∀ x, HasDerivAt v (w x) x)
    (hw : ∀ x, ‖w x‖ ≤ B) (hd : 0 ≤ d) :
    d * ‖v 0‖ ≤ ‖f d‖ + ‖f 0‖ + B * d^2 := by
  have hB := (norm_nonneg _).trans (hw 0)
  have h : ∀ x ∈ Ico (0 : ℝ) d, ‖v x - v 0‖ ≤ B*d := by
    intro x hx
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t _ => (hv t).hasDerivWithinAt) (fun t _ => hw t) x
      (show x ∈ Icc 0 d from ⟨hx.1,hx.2.le⟩)
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left hx.2.le hB)
  have h' (x : ℝ) : HasDerivAt (fun t => f t - t • v 0) (v x - v 0) x := by
    simpa only [one_smul] using (hf x).fun_sub ((hasDerivAt_id' x).smul_const (v 0))
  have he := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun t _ => (h' t).hasDerivWithinAt) h d (right_mem_Icc.mpr hd)
  rw [zero_smul,sub_zero,sub_zero,sub_right_comm,norm_sub_rev] at he
  rw [show d * ‖v 0‖ = ‖d • v 0‖ by rw [norm_smul,Real.norm_of_nonneg hd]]
  calc
    _ ≤ ‖f d - f 0‖ + ‖d • v 0 - (f d - f 0)‖ := by
      have hle := norm_add_le (d • v 0 - (f d - f 0)) (f d - f 0)
      rwa [sub_add_cancel,add_comm] at hle
    _ ≤ (‖f d‖ + ‖f 0‖) + B*d*d := add_le_add (norm_sub_le _ _) he
    _ = _ := by ring

end StrongAdditivity
