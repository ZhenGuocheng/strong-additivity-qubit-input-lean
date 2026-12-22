import StrongAdditivity.TaylorBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! # The logarithmic mean on distinct positive eigenvalues -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def lm (x y : ℝ) := (x-y)/(log x - log y)

theorem lm_symm (x y : ℝ) : lm x y = lm y x := by
  rw [lm,lm,← neg_sub y x,← neg_sub (log y) (log x),neg_div_neg_eq]

theorem lm_pos {x y : ℝ} (hy : 0 < y) (h : y < x) : 0 < lm x y :=
  div_pos (sub_pos.mpr h) (sub_pos.mpr (log_lt_log hy h))

theorem lm_mul {x y : ℝ} (hy : 0 < y) (h : y < x) :
    lm x y * (log x - log y) = x-y :=
  div_mul_cancel₀ _ (sub_pos.mpr (log_lt_log hy h)).ne'

theorem log_gap {x y : ℝ} (hy : 0 < y) (h : y < x) :
    2*(x-y) < (x+y)*(log x-log y) := by
  let f := fun t : ℝ => (t+y)*(log t-log y)-2*(t-y)
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt f (log t-log y + y/t - 1) t := by
    have hi := hasDerivAt_id' t
    convert (((hi.add_const y).mul ((hasDerivAt_log ht.ne').sub_const (log y))).sub
      ((hi.sub_const y).const_mul 2)) using 1
    field_simp
    ring
  have hm : StrictMonoOn f (Ici y) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici y)
    · exact fun t ht => (hd t (hy.trans_le ht)).continuousAt.continuousWithinAt
    rw [interior_Ici]
    intro t ht
    change y < t at ht
    have hp := hy.trans ht
    rw [(hd t hp).deriv]
    have he := log_lt_sub_one_of_pos (div_pos hy hp) (ne_of_lt ((div_lt_one hp).mpr ht))
    rw [log_div hy.ne' hp.ne'] at he
    linarith
  have he := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr h.le) h
  simpa [f,sub_pos] using he

theorem lm_lt {x y : ℝ} (hy : 0 < y) (h : y < x) : 2 * lm x y < x + y := by
  rw [lm,← mul_div_assoc,div_lt_iff₀ (sub_pos.mpr (log_lt_log hy h))]
  exact log_gap hy h

theorem lm_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    0 < x + y - 2 * lm x y := by
  rcases h.lt_or_gt with e|e
  · rw [lm_symm,add_comm x y]
    exact sub_pos.mpr (lm_lt hx e)
  · exact sub_pos.mpr (lm_lt hy e)

theorem log_ne {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) : log x - log y ≠ 0 := by
  rcases h.lt_or_gt with e|e
  · exact (sub_neg.mpr (log_lt_log hx e)).ne
  · exact (sub_pos.mpr (log_lt_log hy e)).ne'

end StrongAdditivity.Bloch
