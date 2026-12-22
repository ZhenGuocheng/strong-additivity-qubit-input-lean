import StrongAdditivity.PenaltyScore
import StrongAdditivity.Diagonal

/-! # Direct sums for the continuous logarithmic penalties -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I}
    {a c : ℝ}

def oneEntry (z : I → ℂ) : I → CMatrix Unit := diagonalTuple (fun _ => z)

omit [Fintype I] [DecidableEq I] in
theorem diagonal_row (z : A → I → ℂ) (i : I) :
    rowG (diagonalTuple z) i = realDiag (fun j => Complex.normSq (z j i)) := by
  rw [rowG,diagonalTuple,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,realDiag]
  exact congrArg Matrix.diagonal (funext fun _ => Complex.mul_conj _)

omit [Fintype I] [DecidableEq I] in
theorem diagonal_mixing (m : Matching I) (i : I) (z : A → I → ℂ) (t : ℝ) :
    mixing m i (diagonalTuple z) t = ∑ j, mixing m i (oneEntry (z j)) t := by
  have he {D : Type} [DecidableEq D] (d e : D → ℝ) :
      realDiag d + realDiag e = realDiag (fun i => d i + e i) := by
    ext i j
    by_cases h : i = j <;> simp [realDiag,h]
  simp only [oneEntry,mixing,diagonal_row,realDiag_smul,mixGain,he]
  simp only [realDiag,g_diagonal,Fintype.sum_unique,Finset.sum_sub_distrib]

omit [DecidableEq I] in
theorem direct_side (m : Matching I) (z : A → I → ℂ) :
    side m (diagonalTuple z) (Ioc 0 1) =
      ∑ j, side m (oneEntry (z j)) (Ioc 0 1) := by
  rw [side]
  conv_rhs => unfold side; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mixInt,diagonal_mixing,Finset.mul_sum]
  exact integral_finsetSum _ fun j _ => (mix_weight m i (oneEntry (z j)) zero_le_one le_rfl).1

omit [DecidableEq I] in
theorem direct_penalty (u : Regulation I) (z : A → I → ℂ) :
    penalty u (diagonalTuple z) (Ioc 0 1) =
      ∑ j, penalty u (oneEntry (z j)) (Ioc 0 1) := by
  have he {D : Type} [DecidableEq D] (z : D → I → ℂ) :
      adjBlocks (diagonalTuple z) = diagonalTuple (fun i k => star (z i k)) := by
    funext i
    rw [adjBlocks,diagonalTuple,Matrix.diagonal_conjTranspose]
    rfl
  rw [penalty,he,direct_side,direct_side]
  simp only [penalty,oneEntry,he,Finset.sum_add_distrib]

end StrongAdditivity.IntegralProbe
