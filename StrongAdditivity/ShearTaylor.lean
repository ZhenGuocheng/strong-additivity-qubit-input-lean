import StrongAdditivity.LogTaylor

/-! # Affine conjugation at zero and the dimension-independent shear remainder -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y H D Q : CMatrix A} {c r t : ℝ}

def twist (Q : CMatrix A) (r : ℝ) (X : CMatrix A) :=
  (1 - r • Q) * X * (1 + r • Q)

theorem twist_expand (Q : CMatrix A) (r : ℝ) (X : CMatrix A) :
    twist Q r X = X + r • (X*Q - Q*X) - r^2 • (Q*X*Q) := by
  simp only [twist,Matrix.sub_mul,Matrix.mul_add,Matrix.one_mul,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_smul,sq]
  abel

theorem unit_shift_norm (h : ‖Q‖ ≤ 1) (hr : |r| ≤ 1) : ‖1 + r • Q‖ ≤ 2 := by
  rcases isEmpty_or_nonempty A with h' | h'
  · rw [Subsingleton.elim (1 + r • Q) 0,norm_zero]; norm_num
  refine (norm_add_le _ _).trans ?_
  rw [norm_one,norm_smul,Real.norm_eq_abs]
  linarith [mul_le_mul hr h (norm_nonneg _) zero_le_one]

theorem twist_norm (h : ‖Q‖ ≤ 1) (hr : |r| ≤ 1) (X : CMatrix A) :
    ‖twist Q r X‖ ≤ 4 * ‖X‖ := by
  have hm := unit_shift_norm h (r := -r) (by rwa [abs_neg])
  rw [neg_smul,← sub_eq_add_neg] at hm
  exact (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg X)))
    (unit_shift_norm h hr) (norm_nonneg _) (by positivity)).trans_eq (by ring))

theorem twist_change (h : ‖Q‖ ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (D : CMatrix A) :
    ‖twist Q r D - D‖ ≤ 3*r*‖D‖ := by
  have hl := (norm_mul_le Q D).trans (mul_le_of_le_one_left (norm_nonneg _) h)
  have hh := (norm_mul_le D Q).trans (mul_le_of_le_one_right (norm_nonneg _) h)
  have hk := (norm_mul_le (Q*D) Q).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans hl)
  rw [twist_expand,sub_right_comm,add_sub_cancel_left]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,
    abs_of_nonneg (sq_nonneg _)]
  refine (add_le_add (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add hh hl)) hr)
    (mul_le_mul_of_nonneg_left hk (sq_nonneg _))).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (show r^2 ≤ r by nlinarith) (norm_nonneg D)]

theorem twist_taylor (h : ‖Q‖ ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) (hc : 1 ≤ c)
    (hx : Q * X * Q = 0) (hd : ‖D‖ ≤ c) (ht : ‖Y-X-r • D‖ ≤ 9*c^2*r^2) :
    ‖twist Q r Y - X - r • (D + (X*Q - Q*X))‖ ≤ 40*c^2*r^2 := by
  have he : twist Q r Y - X - r • (D + (X*Q - Q*X)) =
      twist Q r (Y-X-r • D) + r • (twist Q r D-D) := by
    have hh : twist Q r X = X + r • (X*Q-Q*X) := by rw [twist_expand,hx,smul_zero,sub_zero]
    have hm : twist Q r (Y-X-r • D) =
        twist Q r Y - twist Q r X - r • twist Q r D := by
      simp only [twist,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul]
    simp only [hm,hh,smul_add,smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr]
  refine (add_le_add ((twist_norm h (by rwa [abs_of_nonneg hr]) _).trans
    (mul_le_mul_of_nonneg_left ht (by norm_num)))
    (mul_le_mul_of_nonneg_left ((twist_change h hr hr' D).trans
      (mul_le_mul_of_nonneg_left hd (by positivity))) hr)).trans ?_
  nlinarith only [mul_le_mul_of_nonneg_right (show 3*c ≤ 4*c^2 by nlinarith) (sq_nonneg r)]

end StrongAdditivity.IntegralProbe
