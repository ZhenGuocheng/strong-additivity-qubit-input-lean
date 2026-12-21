import StrongAdditivity.KernelTail

/-! # Wide bins for a logarithmic spectral parameter -/

noncomputable section
namespace StrongAdditivity

def logBin (t x : ℝ) := ⌊x / t⌋
def remainderBin (t x : ℝ) := x - (logBin t x : ℝ) * t

variable {t : ℝ}

theorem remainderBin_mem (ht : 0 < t) (x : ℝ) :
    0 ≤ remainderBin t x ∧ remainderBin t x < t := by
  have h := (le_div_iff₀ ht).mp (Int.floor_le (x / t))
  have h' := (div_lt_iff₀ ht).mp (Int.lt_floor_add_one (x / t))
  unfold remainderBin logBin
  exact ⟨sub_nonneg.mpr h,by linarith⟩

theorem remainderBin_abs (ht : 0 < t) (x : ℝ) : |remainderBin t x| ≤ t := by
  obtain ⟨h,h'⟩ := remainderBin_mem ht x
  exact (abs_of_nonneg h).trans_le h'.le

theorem gap_of_bins (ht : 0 < t) {x y : ℝ} (h : 1 < |logBin t x - logBin t y|) :
    t ≤ |x-y| := by
  have h₁ := remainderBin_mem ht x
  have h₂ := remainderBin_mem ht y
  unfold remainderBin at h₁ h₂
  rcases le_total (logBin t x) (logBin t y) with he|he
  · rw [abs_of_nonpos (sub_nonpos.mpr he)] at h
    have hh : (logBin t x : ℝ) + 2 ≤ (logBin t y : ℝ) := by
      exact_mod_cast (show logBin t x + 2 ≤ logBin t y by omega)
    linarith only [h₁.2,h₂.1,mul_le_mul_of_nonneg_right hh ht.le,neg_le_abs (x-y)]
  · rw [abs_of_nonneg (sub_nonneg.mpr he)] at h
    have hh : (logBin t y : ℝ) + 2 ≤ (logBin t x : ℝ) := by
      exact_mod_cast (show logBin t y + 2 ≤ logBin t x by omega)
    linarith only [h₂.2,h₁.1,mul_le_mul_of_nonneg_right hh ht.le,le_abs_self (x-y)]

theorem log_gap_tail (ht : 0 < t) {x y : ℝ} (h : 1 < |logBin t x - logBin t y|) :
    (x-y)^2 ≤ (8 * Real.exp (-(t/2))) * Real.exp |x-y| := by
  rw [mul_assoc,← Real.exp_add]
  exact (sq_le_exp_half _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [gap_of_bins ht h])) (by norm_num))

end StrongAdditivity
