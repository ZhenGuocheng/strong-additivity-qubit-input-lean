import StrongAdditivity.LogGap
import StrongAdditivity.MeanRemainder

/-! # Signs in the derivative of the qubit correction -/

noncomputable section
namespace StrongAdditivity.Bloch
open Real Set

def rate (x y : ℝ) :=
  ((log x - log y) - (x-y)*x⁻¹)/(log x-log y)^2

theorem lm_deriv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    HasDerivAt (fun t => lm t y) (rate x y) x := by
  have hd := ((hasDerivAt_id' x).sub_const y).div
    ((hasDerivAt_log hx.ne').sub_const (log y)) (log_ne hx hy h)
  simp only [one_mul] at hd
  exact hd

def correction (x y : ℝ) := ((lm x y)^2 - x*y)/(x+y-2*lm x y)

theorem correction_symm (x y : ℝ) : correction x y = correction y x := by
  rw [correction,correction,lm_symm x y,add_comm x y,mul_comm x y]

def numer (x y l d : ℝ) :=
  (2*l*d-y)*(x+y-2*l) - (l^2-x*y)*(1-2*d)

set_option maxHeartbeats 700000 in
theorem numerator_id {x y z : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (he : exp z = x/y) :
    numer x y ((x-y)/z) ((z-(x-y)*x⁻¹)/z^2) =
      y^2 * (exp z - (z+1)) * rem z / z^4 := by
  rw [numer,rem,Real.exp_neg,he]
  field_simp
  ring

theorem numerator_sign {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    0 ≤ numer x y (lm x y) (rate x y) := by
  have he : exp (log x-log y) = x/y := by rw [exp_sub,exp_log hx,exp_log hy]
  rw [lm,rate,numerator_id hx.ne' hy.ne' (log_ne hx hy h) he]
  exact div_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr
    (Real.add_one_le_exp _))) (rem_nonneg _)) (by positivity)

theorem correction_deriv {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≠ y) :
    ∃ d, HasDerivAt (fun t => correction t y) d x ∧ 0 ≤ d := by
  have hl := lm_deriv hx hy h
  have hi := hasDerivAt_id' x
  have hd := ((hl.pow 2).sub (hi.mul_const y)).div ((hi.add_const y).sub (hl.const_mul 2))
    (lm_ne hx hy h).ne'
  refine ⟨_,hd,div_nonneg ?_ (sq_nonneg _)⟩
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,one_mul]
  exact numerator_sign hx hy h

theorem correction_mono {x y u v : ℝ} (hy : 0 < y) (hxy : y < x)
    (huv : v < u) (hx : x ≤ u) (hv : y ≤ v) :
    correction x y ≤ correction u v := by
  apply le_trans (b := correction u y)
  · apply increasing_between (f := fun t => correction t y) hx
    intro t ht
    exact correction_deriv (hy.trans (hxy.trans_le ht.1)) hy (hxy.trans_le ht.1).ne'
  rw [correction_symm u y,correction_symm u v]
  apply increasing_between (f := fun t => correction t u) hv
  intro t ht
  exact correction_deriv (hy.trans_le ht.1) (hy.trans (hxy.trans_le hx))
    (ht.2.trans_lt huv).ne

def denom (x y : ℝ) := (x-y)^2/(x+y-2*lm x y)

theorem denom_pos {x y : ℝ} (hy : 0 < y) (h : y < x) : 0 < denom x y :=
  div_pos (sq_pos_of_pos (sub_pos.mpr h)) (sub_pos.mpr (lm_lt hy h))

theorem denom_eq {x y : ℝ} (hy : 0 < y) (h : y < x) :
    denom x y = x + y + 2*lm x y + 4*correction x y := by
  have he := (sub_pos.mpr (lm_lt hy h)).ne'
  rw [denom,correction]
  field_simp
  ring

end StrongAdditivity.Bloch
