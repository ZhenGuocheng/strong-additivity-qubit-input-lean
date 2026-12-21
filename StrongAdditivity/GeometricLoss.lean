import StrongAdditivity.BandTail

/-! # Absorbing the mass and square-root losses into a geometric tolerance -/

namespace StrongAdditivity
open Filter Topology

theorem geometric_absorb {r s : ℝ} (hs : 0 ≤ s) (hr : s < r) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A*s^n ≤ r^n := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hs (hs.trans hr.le))
    ((div_lt_one (hs.trans_lt hr)).mpr hr)).const_mul A
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  change A * (s/r)^n < 1 at hn
  rw [div_pow,← mul_div_assoc,div_lt_iff₀ (pow_pos (hs.trans_lt hr) _),one_mul] at hn
  exact hn.le

theorem repaired_loss {L M c s a b d x y : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hs : 0 ≤ s) (hs' : (1+L)*s ≤ 1/2)
    (ha : (a-1)^2 < s^2) (hab : a ≤ b) (hb : b ≤ a + L*s^2)
    (hd : d ≤ L*s^2) (hx : c*a - s^2 < x) (hy : x-y ≤ M*√d) :
    1/2 ≤ b ∧ b ≤ 2 ∧ |b-1| ≤ (1+L)*s ∧
    c*b - (1+|c| * L+M*√L)*s ≤ y := by
  have hs₁ : s ≤ 1/2 := by linarith [mul_nonneg hL hs]
  have hs₂ : s^2 ≤ s := by nlinarith
  have h₁ : -s ≤ a-1 ∧ a-1 ≤ s := abs_le.mp (le_of_sq_le_sq (by rw [sq_abs]; exact ha.le) hs)
  have h₂ := mul_le_mul_of_nonneg_left hs₂ hL
  have h₃ : |b-1| ≤ (1+L)*s := abs_le.mpr ⟨by linarith [mul_nonneg hL hs],by linarith⟩
  have h₄ : √d ≤ √L*s := by
    apply (Real.sqrt_le_sqrt hd).trans_eq
    rw [Real.sqrt_mul hL,Real.sqrt_sq hs]
  have h₅ := mul_le_mul (le_abs_self c) (show b-a ≤ L*s by linarith)
    (sub_nonneg.mpr hab) (abs_nonneg _)
  refine ⟨by linarith,by linarith,h₃,?_⟩
  linarith only [h₅,hx,hs₂,hy,mul_le_mul_of_nonneg_left h₄ hM]

end StrongAdditivity
