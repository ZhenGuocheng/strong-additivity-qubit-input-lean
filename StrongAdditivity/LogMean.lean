import StrongAdditivity.MatrixSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! # A bound for logarithmic divided differences -/

noncomputable section
namespace StrongAdditivity
open Real

theorem log_gap_sqrt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) :
    (log b - log a) * (√a * √b) ≤ b - a := by
  have ha' : 0 < √a := sqrt_pos.2 ha
  have hb' : 0 < √b := sqrt_pos.2 hb
  have hx := Real.self_le_sinh_iff.mpr
    (sub_nonneg.mpr (log_le_log ha' (sqrt_le_sqrt hab)))
  rw [Real.sinh_eq, exp_neg, exp_sub, exp_log ha', exp_log hb', inv_div,
    log_sqrt ha.le, log_sqrt hb.le] at hx
  calc
    _ = (log b / 2 - log a / 2) * (2 * (√a * √b)) := by ring
    _ ≤ ((√b / √a - √a / √b) / 2) * (2 * (√a * √b)) :=
      mul_le_mul_of_nonneg_right hx (by positivity)
    _ = b - a := by
      field_simp
      nlinarith [sq_sqrt ha.le, sq_sqrt hb.le]

theorem log_diff_ordered {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 ≤ (log b - log a) / (b - a) ∧
    (log b - log a) / (b - a) ≤ 1 / (√a * √b) := by
  have hb := ha.trans hab
  exact ⟨div_nonneg (sub_nonneg.mpr (log_le_log ha hab.le)) (sub_nonneg.mpr hab.le),
    (div_le_div_iff₀ (sub_pos.mpr hab) (by positivity)).mpr
      (by rw [one_mul]; exact log_gap_sqrt ha hb hab.le)⟩

theorem log_diff_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ dslope log a b ∧ dslope log a b ≤ 1 / (√a * √b) := by
  rcases lt_trichotomy a b with h | h | h
  · rw [dslope_of_ne _ h.ne', slope_def_field]
    exact log_diff_ordered ha h
  · subst b
    rw [dslope_same, (Real.hasDerivAt_log ha.ne').deriv, Real.mul_self_sqrt ha.le, one_div]
    exact ⟨by positivity, le_rfl⟩
  · rw [dslope_of_ne _ h.ne, slope_def_field, ← neg_sub (log a), ← neg_sub a,
      neg_div_neg_eq, mul_comm (√a)]
    exact log_diff_ordered hb h

end StrongAdditivity
