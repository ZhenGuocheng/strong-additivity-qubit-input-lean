import StrongAdditivity.ReducedResidual
import StrongAdditivity.LinkBracket
import StrongAdditivity.LinkMultiplier

/-! # The two off-diagonal blocks of the reduced residual -/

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

theorem tile_reduced (m : LinkKind) (Y N : I → CMatrix A) (i k : I) (c r : ℝ) (b : Bool) :
    tile b (!b) (reduced m Y N i k c r) =
      -(gain c (!b) • linkBracket (N (atLabel i k b)) (N (atLabel i k (!b)))
        (Y (atLabel i k (!b))) (tile b (!b) (testLog m Y i k c r))) := by
  rw [reduced,tile_sub,baseFactor,baseFactor,diagonalBlocks,diagonalBlocks,tile_label,
    ite_eq_right (by cases b <;> decide),sub_zero,tile_right,Matrix.mul_smul,commMat,
    tile_sub,tile_left,tile_right,linkBracket,← smul_neg,← Matrix.neg_mul,neg_sub]
  rfl

theorem tile_residual_bound (hn : m = .row → N k = N i) (Y : I → CMatrix A) (c : ℝ)
    (hr : r ∈ Icc (0:ℝ) (1/2)) (b : Bool) :
    gain c (!b) * HS (linkBracket (N (atLabel i k b)) (N (atLabel i k (!b)))
        (Y (atLabel i k (!b))) (tile b (!b) (testLog m Y i k c r))) ≤
      2 * √(rawSquare m Y N i k (coordinates (c,r))) := by
  have h := (tile_hs b (!b) _).trans (reduced_hs hn Y c hr)
  rw [tile_reduced,HS_neg,HS_smul,abs_of_pos (gain_pos _ _)] at h
  exact h

end StrongAdditivity.IntegralProbe
