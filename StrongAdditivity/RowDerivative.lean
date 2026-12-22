import StrongAdditivity.TaylorTiles
import StrongAdditivity.LinkMultiplier

/-! # The shear correction and the two opposite signs of the row kernel -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}

theorem row_derivative (h : ∀ i, IsUnit (Y i)) (i k : I) (c : ℝ) (b : Bool) :
    tile b (!b) (firstLog .row (baseFactor Y i k c)) =
    derivativeBlock .row (Y (atLabel i k b)) (Y (atLabel i k (!b))) (signedShift b c) := by
  let U (e : Bool) := eigU (Y (atLabel i k e))
  apply between_inj (U b) (U (!b))
  ext a d
  have ha := scaled_pos h i k c b a
  have hd := scaled_pos h i k c (!b) d
  have hl (X Z : CMatrix A) : between (U b) (U (!b)) (X+Z) a d =
      between (U b) (U (!b)) X a d + between (U b) (U (!b)) Z a d := by
    simp only [between,Matrix.mul_add,Matrix.add_mul,Matrix.add_apply]
  rw [firstLog,tile_add,hl,shear_tile h,base_square]
  unfold U
  rw [entry_formula (base_pos h i k c) _ _ _ (scaled_frame Y i k c b)
      (scaled_frame Y i k c (!b)) (scaled_pos h i k c b) (scaled_pos h i k c (!b)),
    row_tile,derivativeBlock,mult_entry,← scaled_gap h]
  cases b
  · have he := between_right (U false) (scaled_frame Y i k c true) 1 a d
    rw [Matrix.one_mul] at he
    simp only [Bool.not_false,Bool.false_eq_true,ite_false,testKernel,linkV] at *
    unfold U at he
    rw [he,between_diff (frame_cfc (scaled_frame Y i k c false) Real.log)
      (frame_cfc (scaled_frame Y i k c true) Real.log),
      mul_comm (between _ _ _ _ _),← mul_assoc,← Complex.ofReal_mul,entry_shift ha hd,
      ← add_mul,← Complex.ofReal_add,Harmonic.shift_balance]
  · have he := between_left (U false) (scaled_frame Y i k c true) 1 a d
    rw [Matrix.mul_one] at he
    simp only [Bool.not_true,ite_true,testKernel,linkV] at *
    unfold U at he
    rw [he,← mul_assoc,← Complex.ofReal_mul,mul_comm (dslope _ _ _),log_slope_kernel ha hd]
    simp [between]

end StrongAdditivity.IntegralProbe
