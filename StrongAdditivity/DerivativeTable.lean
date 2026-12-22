import StrongAdditivity.RowDerivative
import StrongAdditivity.ColumnDerivative
import StrongAdditivity.ProbeRightDerivative

/-! # Derivative table and uniform remainders for both orientations -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}
variable {m : LinkKind}

theorem derivative_formula (h : ∀ i, IsUnit (Y i)) (m : LinkKind)
    (i k : I) (c : ℝ) (b : Bool) :
    tile b (!b) (firstLog m (baseFactor Y i k c)) =
    derivativeBlock m (Y (atLabel i k b)) (Y (atLabel i k (!b))) (signedShift b c) := by
  cases m
  · exact row_derivative h i k c b
  · exact col_derivative h i k c b

theorem derivatives (h : ∀ i, IsUnit (Y i)) (hh : Controlled m Y i k c L) (b : Bool) :
    tile b (!b) (testLog m Y i k c 0) = 0 ∧
    HasDerivWithinAt (fun r => tile b (!b) (testLog m Y i k c r))
      (derivativeBlock m (Y (atLabel i k b)) (Y (atLabel i k (!b))) (signedShift b c))
      (Ici 0) 0 := by
  rw [← derivative_formula h]
  exact first_variation h hh b

theorem derivative_error (h : ∀ i, IsUnit (Y i)) (hh : Controlled m Y i k c L)
    (hr : r ∈ Icc (0:ℝ) (1/2)) (hs : 8*L*r ≤ 1) (b : Bool) :
    ‖tile b (!b) (testLog m Y i k c r) - r •
      derivativeBlock m (Y (atLabel i k b)) (Y (atLabel i k (!b))) (signedShift b c)‖ ≤
      40*(2*L)^2*r^2 := by
  rw [← derivative_formula h]
  exact off_taylor h hh hr hs b

theorem lower_adjoint (m : LinkKind) (x y : CMatrix A) (c : ℝ) :
    (derivativeBlock m y x (-c))ᴴ =
    mixedKernel x y (linkV m x y) (fun d => ↑(match m with
      | .row => shiftKernel (-(c+d))
      | .col => Harmonic.psi (c+d))) := by
  have he : (linkV m y x)ᴴ = linkV m x y := by
    cases m <;> simp [linkV]
  apply between_inj (eigU x) (eigU y)
  ext a d
  rw [between_adj,Matrix.conjTranspose_apply,derivativeBlock,mult_entry,mult_entry,
    star_mul',Complex.star_def,Complex.conj_ofReal,← Complex.star_def,← Matrix.conjTranspose_apply,
    ← between_adj,he]
  have hg : -c + logGap y x d a = -(c + logGap x y a d) := by unfold logGap; ring
  rw [hg]
  cases m <;> simp only [testKernel,Harmonic.psi_even]

end StrongAdditivity.IntegralProbe
