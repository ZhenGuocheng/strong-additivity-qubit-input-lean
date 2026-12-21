import StrongAdditivity.TaylorBounds
import StrongAdditivity.LogMean

/-! # A lower bound for the logarithmic mean denominator -/

noncomputable section
namespace StrongAdditivity
open Real Set

theorem log_root_ordered {x y : ℝ} (hy : 0 < y) (h : y ≤ x) :
    4 * (x-y)^2 ≤ (x^2-y^2) * (Real.log (x^2) - Real.log (y^2)) := by
  let F := fun t : ℝ => (t + y + y) * (Real.log (t + y) - Real.log y) - 2 * t
  have hh : F 0 ≤ F (x-y) := by
    apply increment_nonneg (sub_nonneg.mpr h)
    intro t ht
    have hp := add_pos_of_nonneg_of_pos ht.1 hy
    have hd := (hasDerivAt_id' t).add_const y
    refine ⟨_,((hd.add_const y).mul
      ((hd.log hp.ne').sub_const (Real.log y))).sub ((hasDerivAt_id' t).const_mul 2),?_⟩
    have he := Real.log_le_sub_one_of_pos (div_pos hy hp)
    rw [Real.log_div hy.ne' hp.ne',div_eq_mul_inv] at he
    simp only [one_mul,mul_one,one_div]
    have hr : (t+y+y)*(t+y)⁻¹ = 1 + y*(t+y)⁻¹ := by rw [add_mul,mul_inv_cancel₀ hp.ne']
    linarith
  simp only [F,zero_add,sub_self,mul_zero,sub_add_cancel] at hh
  rw [Real.log_pow,Real.log_pow]
  norm_num
  nlinarith only [mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h)]

theorem log_root_bound {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    4 * (x-y)^2 ≤ (x^2-y^2) * (Real.log (x^2) - Real.log (y^2)) := by
  rcases le_total y x with h|h
  · exact log_root_ordered hy h
  · rw [← neg_sub y x,neg_sq,← neg_sub (y^2) (x^2),
      ← neg_sub (Real.log (y^2)) (Real.log (x^2)),neg_mul_neg]
    exact log_root_ordered hx h

end StrongAdditivity
