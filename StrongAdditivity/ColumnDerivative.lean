import StrongAdditivity.TaylorTiles
import StrongAdditivity.PolarEntry

/-! # The column derivative on both off-diagonal blocks -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}

theorem col_derivative (h : ∀ i, IsUnit (Y i)) (i k : I) (c : ℝ) (b : Bool) :
    tile b (!b) (firstLog .col (baseFactor Y i k c)) =
    derivativeBlock .col (Y (atLabel i k b)) (Y (atLabel i k (!b))) (signedShift b c) := by
  apply between_inj (eigU (Y (atLabel i k b))) (eigU (Y (atLabel i k (!b))))
  ext a d
  rw [firstLog,base_square,entry_formula (base_pos h i k c) _ _ _ (scaled_frame Y i k c b)
      (scaled_frame Y i k c (!b)) (scaled_pos h i k c b) (scaled_pos h i k c (!b)),
    col_tile,derivativeBlock,mult_entry,← scaled_gap h]
  have he := col_factor_entry (h (atLabel i k b)) (h (atLabel i k (!b)))
    (gain_pos c b) (gain_pos c (!b)) a d
  change _ * between _ _ ((gain c b * gain c (!b)) •
    (Y (atLabel i k b) * (Y (atLabel i k (!b)))ᴴ)) a d = _
  rw [he,← mul_assoc,← Complex.ofReal_mul]
  exact congrArg (fun t : ℝ => Complex.ofReal t * between (eigU (Y (atLabel i k b)))
    (eigU (Y (atLabel i k (!b)))) (linkV .col (Y (atLabel i k b)) (Y (atLabel i k (!b)))) a d)
    (entry_psi (scaled_pos h i k c b a)
    (scaled_pos h i k c (!b) d))

end StrongAdditivity.IntegralProbe
