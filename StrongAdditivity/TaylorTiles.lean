import StrongAdditivity.TestTaylor

/-! # Off-diagonal coefficients of the row shear and column correlation -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}

theorem row_tile (Y : I → CMatrix A) (i k : I) (c : ℝ) (b : Bool) :
    tile b (!b) (linGram .row (baseFactor Y i k c)) = baseGram Y i k c true := by
  let F := baseFactor Y i k c
  have he : linGram .row F = labelOp (baseGram Y i k c) * (jump A)ᴴ +
      jump A * labelOp (baseGram Y i k c) := by
    rw [linGram,cross,Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (jump A)]
    unfold F
    rw [base_square]
  rw [he,tile_add,tile_left,tile_right,tile_adj]
  cases b <;> simp [tile_jump]

theorem col_tile (Y : I → CMatrix A) (i k : I) (c : ℝ) (b : Bool) :
    tile b (!b) (linGram .col (baseFactor Y i k c)) =
      (gain c b * gain c (!b)) •
        (Y (if b then k else i) * (Y (if !b then k else i))ᴴ) := by
  rw [linGram,baseFactor,diagonalBlocks,labelOp_adj,tile_right,tile_left,tile_add,tile_adj]
  cases b <;> simp [tile_jump,gain,smul_smul] <;> rw [mul_comm]

theorem shear_tile (h : ∀ i, IsUnit (Y i)) (i k : I) (c : ℝ) (b : Bool) :
    let X := logLeft (baseFactor Y i k c)
    tile b (!b) (X * jump A - jump A * X) = if b then 0 else
      cfc Real.log (baseGram Y i k c false) - cfc Real.log (baseGram Y i k c true) := by
  dsimp only
  rw [base_log h,tile_sub,tile_left,tile_right]
  cases b <;> simp [tile_jump]

end StrongAdditivity.IntegralProbe
