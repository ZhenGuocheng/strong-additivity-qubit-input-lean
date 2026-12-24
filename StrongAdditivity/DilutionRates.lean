import StrongAdditivity.PreparationRates

/-! # Linear moment bounds and rounding to whole entangled pairs -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace Preparation
open Filter

theorem linear_growth (b : ℝ) {g : ℝ} (hg : 0 < g) :
    ∀ᶠ n : ℕ in atTop, b < n * g := by
  obtain ⟨k,hk⟩ := exists_nat_gt (b / g)
  filter_upwards [eventually_ge_atTop k] with n hn
  exact (div_lt_iff₀ hg).mp (hk.trans_le (Nat.cast_le.mpr hn))

theorem linear_gap (b c : ℝ) {a r ε : ℝ} (hr : a < r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x y : ℝ, x ≤ n * a + b → y ≤ n * c + b →
      x < n * r ∧ y < (n * r - x)^2 * ε^2 := by
  let g := (r-a)/2
  have hg : 0 < g := by unfold g; linarith
  filter_upwards [eventually_gt_atTop (0 : ℕ), linear_growth b hg,
    linear_growth (c + |b|) (show 0 < g^2 * ε^2 from by positivity)] with n hn hb hc
  intro x y hx hy
  have hp : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hd : (n : ℝ) * g < n * r - x := by
    unfold g at *
    linarith
  have hz : 0 < (n : ℝ) * g := by positivity
  refine ⟨by linarith,?_⟩
  have hm := mul_lt_mul_of_pos_left hc (show 0 < (n : ℝ) from by positivity)
  have ha := (le_abs_self b).trans (le_mul_of_one_le_left (abs_nonneg b) hp)
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hz.le hd.le 2) (sq_nonneg ε))
  linarith

theorem rounded_rates {r ε : ℝ} (hr : 0 ≤ r) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, n * r ≤ m * Real.log 2 ∧ |rate m n - r| < ε := by
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  filter_upwards [eventually_gt_atTop (0 : ℕ),linear_growth (Real.log 2) he] with n hn hc
  have hp : 0 < (n : ℝ) := by positivity
  let m := ⌈(n : ℝ) * r / Real.log 2⌉₊
  have hu : n * r ≤ m * Real.log 2 := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have hw : (m : ℝ) < n * r / Real.log 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hf := (lt_div_iff₀ hl).mp (show (m : ℝ) - 1 < n * r / Real.log 2 from
    by linarith)
  refine ⟨m,hu,?_⟩
  have h₁ : r ≤ rate m n := (le_div_iff₀ hp).mpr (by linarith)
  rw [abs_of_nonneg (sub_nonneg.mpr h₁),sub_lt_iff_lt_add,rate,div_lt_iff₀ hp]
  linarith

end Preparation

end StrongAdditivity
