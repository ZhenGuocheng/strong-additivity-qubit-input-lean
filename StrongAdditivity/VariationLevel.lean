import StrongAdditivity.FullWindow
import StrongAdditivity.MatrixErrors

/-! # Real cutoff scales and the change between the maximum and tuple norms -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {s : DecayScale}

structure Level (s : DecayScale) where
  rate : ℕ → ℝ
  pos : ∀ j, 0 < rate j
  small : ∀ j, rate j ≤ 1
  fast_rate : s.Fast rate
  moderate_window : s.Moderate (fun j => window (rate j))

namespace Level
variable (d : Level s) (n : ℕ)

def auxiliary (j : ℕ) := min 1 (((n:ℝ)+1) * d.rate j)

theorem aux_pos (j : ℕ) : 0 < d.auxiliary n j :=
  lt_min zero_lt_one (mul_pos (by positivity) (d.pos j))

theorem aux_small (j : ℕ) : d.auxiliary n j ≤ 1 := min_le_left _ _

theorem aux_fast : s.Fast (d.auxiliary n) := by
  apply ((DecayScale.Moderate.const s ((n:ℝ)+1)).mul_fast d.fast_rate).of_bound
  exact Eventually.of_forall fun j => (abs_of_pos (d.aux_pos n j)).trans_le (min_le_right _ _)

theorem aux_eq : ∀ᶠ j in atTop, d.auxiliary n j = ((n:ℝ)+1) * d.rate j := by
  have h := (DecayScale.Moderate.const s ((n:ℝ)+1)).mul_fast d.fast_rate
  filter_upwards [h 0] with j hj
  rw [pow_zero] at hj
  exact min_eq_right ((le_abs_self _).trans hj)

theorem aux_window : s.Moderate (fun j => window (d.auxiliary n j)) := by
  apply d.moderate_window.of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (window_nonneg (d.aux_pos n j) (d.aux_small n j)),window,window]
  have he : d.rate j ≤ d.auxiliary n j :=
    le_min (d.small j) (le_mul_of_one_le_left (d.pos j).le (by simp))
  linarith only [Real.log_le_log (d.pos j) he]

theorem aux_transfer {f : ℕ → ℝ}
    (h : s.Negligible (fun j => d.auxiliary n j ^ 2) f) :
    s.Negligible (fun j => d.rate j ^ 2) f := by
  unfold DecayScale.Negligible at *
  apply (h.mul_mod (DecayScale.Moderate.const s (((n:ℝ)+1)^2))).mono
  filter_upwards [d.aux_eq n] with j hj
  rw [hj]
  apply le_of_eq
  congr 1
  have hp := d.pos j
  field_simp

theorem aux_cover {f : ℕ → ℝ}
    (h : ∀ᶠ j in atTop, f j ≤ √(n:ℝ) * d.rate j ^ 128) :
    ∀ᶠ j in atTop, f j ≤ d.auxiliary n j ^ 128 := by
  filter_upwards [h,d.aux_eq n] with j hj he
  rw [he,mul_pow]
  apply hj.trans
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (d.pos _).le _)
  apply le_trans _ (le_self_pow₀ (by simp : (1:ℝ) ≤ (n:ℝ)+1) (by decide : 128 ≠ 0))
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [Nat.cast_nonneg (α := ℝ) n]⟩

end Level

end StrongAdditivity.IntegralProbe
