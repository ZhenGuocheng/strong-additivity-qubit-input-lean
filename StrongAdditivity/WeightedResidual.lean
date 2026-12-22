import StrongAdditivity.ResidualTiles
import StrongAdditivity.ProbeWindow
import StrongAdditivity.WindowSquare

/-! # Polynomial cost of removing the gain and the exponential density -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}
variable {m : LinkKind} {D : ℝ}

theorem scaled_error {d t q : ℝ} (hq : 0 ≤ q) (hc : |c| ≤ D) (ht : 0 ≤ t)
    (hd : 1 ≤ 2 * Real.exp D * d) (he : d*t ≤ 2*√q) :
    t ≤ 4 * (Real.exp D)^2 * √(Real.exp (-|c|) * q) := by
  have h₀ : 0 ≤ D := (abs_nonneg c).trans hc
  have hs : √q ≤ Real.exp D * √(Real.exp (-|c|) * q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt hq,mul_pow,Real.sq_sqrt (by positivity),sq,← mul_assoc,
      ← Real.exp_add,← Real.exp_add]
    exact le_mul_of_one_le_left hq (Real.one_le_exp (by linarith))
  calc
    t ≤ (2*Real.exp D*d)*t := le_mul_of_one_le_left ht hd
    _ = 2*Real.exp D*(d*t) := by ring
    _ ≤ 2*Real.exp D*(2*(Real.exp D*√(Real.exp (-|c|)*q))) :=
      mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left hs (by norm_num)))
        (by positivity)
    _ = _ := by ring

theorem raw_pos (m : LinkKind) (Y N : I → CMatrix A) (i k : I) (z : Parameter) :
    0 ≤ rawSquare m Y N i k z := by
  cases m <;> simp only [rawSquare,rowSquare,colSquare,← HS_sq] <;> positivity

theorem weighted_tile (hn : m = .row → N k = N i) (Y : I → CMatrix A)
    (hc : |c| ≤ D) (hr : r ∈ Icc (0:ℝ) (1/2)) (b : Bool) :
    HS (linkBracket (N (atLabel i k b)) (N (atLabel i k (!b)))
        (Y (atLabel i k (!b))) (tile b (!b) (testLog m Y i k c r))) ≤
      4 * (Real.exp D)^2 * √(densitySquare (rawSquare m Y N i k) (c,r)) := by
  exact scaled_error (raw_pos _ _ _ _ _ _) hc (HS_nonneg _) (gain_lower hc (!b))
    (tile_residual_bound hn Y c hr b)

end StrongAdditivity.IntegralProbe
