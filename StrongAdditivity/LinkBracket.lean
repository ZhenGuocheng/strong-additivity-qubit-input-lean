import StrongAdditivity.RemoveShear
import StrongAdditivity.DualJump

/-! # Weighted commutators and error propagation in Hilbert–Schmidt norm -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}
variable {T S Z H R : CMatrix A} {D : ℝ}

def linkBracket (T S R Z : CMatrix A) := (T*Z - Z*S)*R

omit [DecidableEq A] in
theorem bracket_sub (T S R H Z : CMatrix A) :
    linkBracket T S R (H-Z) = linkBracket T S R H - linkBracket T S R Z := by
  simp only [linkBracket,Matrix.mul_sub,Matrix.sub_mul]
  abel

omit [DecidableEq A] in
theorem bracket_smul (T S R Z : CMatrix A) (r : ℝ) :
    linkBracket T S R (r • Z) = r • linkBracket T S R Z := by
  rw [linkBracket,linkBracket,Matrix.smul_mul,Matrix.mul_smul,← smul_sub,Matrix.smul_mul]

theorem bracket_bound (T S R Z : CMatrix A) :
    HS (linkBracket T S R Z) ≤ (‖T‖+‖S‖)*HS R*‖Z‖ := by
  rw [linkBracket]
  apply (HS_mul_left _ _).trans
  rw [mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (HS_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [add_mul,mul_comm ‖S‖]
  exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)

theorem bracket_control (hr : 0 ≤ r) (he : ‖H-r • Z‖ ≤ D*r^2) (T S R : CMatrix A) :
    r * HS (linkBracket T S R Z) ≤ HS (linkBracket T S R H) +
      (‖T‖+‖S‖)*HS R*(D*r^2) := by
  have hm := (bracket_bound T S R (H-r • Z)).trans
    (mul_le_mul_of_nonneg_left he (mul_nonneg (by positivity) (HS_nonneg _)))
  rw [bracket_sub,bracket_smul] at hm
  have ht := (neg_le_abs _).trans ((HS_abs (linkBracket T S R H)
    (r • linkBracket T S R Z)).trans hm)
  rw [HS_smul,abs_of_nonneg hr] at ht
  linarith

end StrongAdditivity.IntegralProbe
