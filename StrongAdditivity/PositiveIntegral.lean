import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith

/-! # Integrating the positive part on a translated interval -/

namespace StrongAdditivity
open Set MeasureTheory intervalIntegral

theorem integral_pos_from_zero (a : ℝ) :
    (∫ t in (0:ℝ)..a, max t 0) = (max a 0)^2 / 2 := by
  rcases le_total 0 a with h|h
  · have he : (∫ t in (0:ℝ)..a, max t 0) = ∫ t in (0:ℝ)..a, t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le h]
      exact fun _ ht => max_eq_left ht.1
    rw [he,integral_id,max_eq_left h]
    ring
  · have he : (∫ t in (0:ℝ)..a, max t 0) = ∫ _t in (0:ℝ)..a, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_ge h]
      exact fun _ ht => max_eq_right ht.2
    rw [he,max_eq_right h]
    simp

theorem integral_posPart (a b : ℝ) :
    (∫ t in a..b, max t 0) = (max b 0)^2/2 - (max a 0)^2/2 := by
  have h : Continuous (fun t : ℝ => max t 0) := continuous_id.max continuous_const
  rw [← integral_pos_from_zero,← integral_pos_from_zero,
    intervalIntegral.integral_interval_sub_left (h.intervalIntegrable _ _) (h.intervalIntegrable _ _)]

theorem posPart_exact {R z : ℝ} (hr : |z| ≤ R) :
    (∫ t in (z-R)..(z+R), max t 0) = (z+R)^2/2 := by
  rw [integral_posPart,max_eq_left (by linarith [(abs_le.mp hr).1] : 0 ≤ z+R),
    max_eq_right (sub_nonpos.mpr (abs_le.mp hr).2)]
  ring

theorem posPart_error {R : ℝ} (hr : 0 ≤ R) (z : ℝ) :
    |(∫ t in (z-R)..(z+R), max t 0) - (z+R)^2/2| ≤ z^2/2 := by
  rcases le_total R z with h|h
  · rw [integral_posPart, max_eq_left (by linarith : 0 ≤ z+R),
      max_eq_left (by linarith : 0 ≤ z-R), abs_le]
    constructor <;> nlinarith [sq_nonneg z]
  rcases le_total (-R) z with h'|h'
  · rw [posPart_exact (abs_le.mpr ⟨h',h⟩),sub_self,abs_zero]
    positivity
  rw [integral_posPart,max_eq_right (by linarith : z+R ≤ 0),
    max_eq_right (sub_nonpos.mpr h),abs_le]
  constructor <;> nlinarith [sq_nonneg z]

end StrongAdditivity
