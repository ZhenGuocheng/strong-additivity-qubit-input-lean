import StrongAdditivity.EntropyLift

/-! # The two boundary angles of the logarithm -/

noncomputable section
namespace StrongAdditivity.Reflection
open Filter Topology Complex

def signedLog (x : ℂ) : ℂ := if 0 ≤ x.re then log x else log (-x)

theorem signedLog_neg {x : ℂ} (hx : x.re ≠ 0) : signedLog (-x) = signedLog x := by
  unfold signedLog
  rw [neg_re,neg_neg]
  rcases hx.lt_or_gt with h|h <;> split_ifs <;> first | rfl | linarith

theorem log_right {a x : ℂ} (ha : 0 ≤ a.re) (h0 : a ≠ 0) (hx : 0 < x.re) :
    log (a * x) = log a + log x := by
  have h := abs_le.mp (abs_arg_le_pi_div_two_iff.mpr ha)
  have g := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx))
  exact log_mul h0 (by intro he; simp [he] at hx) ⟨by linarith,by linarith⟩

theorem up_zero (x : ℂ) : up 0 x = x ^ 2 * log (-I * x) := by simp [up,mul_comm]

theorem far_positive {z x : ℂ} (hz : 0 ≤ z.im) (h0 : z ≠ 0)
    (hx : 0 < x.re) (h : 0 ≤ (z*x).im) :
    liftE 0 (z*x) = ((z*x)^2 * (log (-I*z) + signedLog x)).re := by
  rw [liftE,ite_eq_left h,up_zero,← mul_assoc,log_right (by simp [hz])
    (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) h0) hx,signedLog,ite_eq_left hx.le]

theorem far_exact {z x : ℂ} (hz : 0 ≤ z.im) (h0 : z ≠ 0)
    (hx : x.re ≠ 0) (h : 0 ≤ x.re * (z*x).im) :
    liftE 0 (z*x) = ((z*x)^2 * (log (-I*z) + signedLog x)).re := by
  rcases hx.lt_or_gt with h'|h'
  · have hi : 0 ≤ (z * -x).im := by
      rw [mul_neg,neg_im]
      exact neg_nonneg.mpr (nonpos_of_mul_nonneg_right h h')
    have he := far_positive hz h0 (show 0 < (-x).re by rw [neg_re]; linarith) hi
    rwa [mul_neg,lift_neg,neg_sq,signedLog_neg hx] at he
  exact far_positive hz h0 h' (nonneg_of_mul_nonneg_right h h')

theorem near_positive {x : ℂ} (hx : 0 < x.re) :
    (x^2 * (log (-I) + signedLog x)).re ≤ liftE 0 x := by
  by_cases h : 0 ≤ x.im
  · simpa using (far_positive (z := 1) (by simp) one_ne_zero hx (by simpa using h)).ge
  rw [liftE,ite_eq_right h,up_zero,neg_sq,neg_mul_neg,
    log_right (by simp) I_ne_zero hx,signedLog,ite_eq_left hx.le,log_I,log_neg_I]
  simp only [sq,mul_re,mul_im,add_re,add_im,neg_re,neg_im,div_ofNat_re,div_ofNat_im,
    ofReal_re,ofReal_im,I_re,I_im]
  linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg Real.pi_pos.le hx.le)
    (le_of_not_ge h)]

theorem near_lower {x : ℂ} (hx : x.re ≠ 0) :
    (x^2 * (log (-I) + signedLog x)).re ≤ liftE 0 x := by
  rcases hx.lt_or_gt with h|h
  · simpa only [neg_sq,signedLog_neg hx,lift_neg] using
      near_positive (show 0 < (-x).re by rw [neg_re]; linarith)
  exact near_positive h

theorem near_eq {x : ℂ} (hx : 0 < x.re) (hi : 0 ≤ x.im) :
    liftE 0 x = (x^2 * (log (-I) + signedLog x)).re := by
  simpa using far_positive (z := 1) (by simp) one_ne_zero hx (by simpa using hi)

end StrongAdditivity.Reflection
