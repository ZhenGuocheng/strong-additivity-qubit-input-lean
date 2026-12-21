import StrongAdditivity.MaskedDirection

/-! # The cost of deleting matrix entries from distant logarithmic bins -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {X Y L R : CMatrix A} {t r : ℝ}

theorem logMask_error (ht : 0 < t) (x y : A → ℝ) (M : CMatrix A) :
    hsSq (logMask t x y M - (realDiag x * M - M * realDiag y)) ≤
      (8 * Real.exp (-(t/2))) *
        ∑ i, ∑ j, Real.exp |x i - y j| * Complex.normSq (M i j) := by
  rw [hsSq_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.sub_apply,realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal,logMask,
    Matrix.of_apply]
  have he : (x i : ℂ) * M i j - M i j * (y j : ℂ) =
      ((x i - y j : ℝ) : ℂ) * M i j := by push_cast; ring
  rw [he]
  split
  · rw [sub_self,Complex.normSq_zero]
    exact mul_nonneg (by positivity) (mul_nonneg (Real.exp_pos _).le (Complex.normSq_nonneg _))
  · rename_i h
    rw [zero_sub,Complex.normSq_neg,Complex.normSq_mul,Complex.normSq_ofReal,← sq,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (log_gap_tail ht (lt_of_not_ge h)) (Complex.normSq_nonneg _)

def mixedLog (Y X Z : CMatrix A) := logLeft Y * Z - Z * logRight X

theorem mixedLog_left (Y X L : CMatrix A) :
    mixedLog Y X (L * X) = (logLeft Y * L - L * logLeft X) * X := by
  have he : X * logRight X = logLeft X * X := (gamma_logRight X).symm
  rw [mixedLog,Matrix.sub_mul,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_assoc,he]

theorem mixedLog_right (Y X R : CMatrix A) :
    mixedLog Y X (Y * R) = Y * (logRight Y * R - R * logRight X) := by
  have he : logLeft Y * Y = Y * logRight Y := gamma_logRight Y
  rw [mixedLog,← Matrix.mul_assoc,he,Matrix.mul_sub,Matrix.mul_assoc,Matrix.mul_assoc]

theorem SquareFrame.cut_error (F : SquareFrame Y) (G : SquareFrame X) (ht : 0 < t)
    (he : L * X = Y * R) (hr : 0 < r) (hl : ‖L‖ ≤ r) (hu : ‖R‖ ≤ r) :
    hsSq (F.cutL G t L * X - mixedLog Y X (L * X)) ≤
      (8 * Real.exp (-(t/2))) * (r^2 * hsSq Y + r^2 * hsSq X) := by
  rw [← mixed_sq F.U G.V, mixed_sub, F.cutL_map, mixedLog, mixed_sub,
    mixed_mul F.U F.U G.V (logLeft Y), mixed_mul F.U G.V G.V (L * X),
    F.left,G.right]
  exact (logMask_error ht _ _ _).trans
    (mul_le_mul_of_nonneg_left (transport_moment F G he hr hl hu) (by positivity))

end StrongAdditivity
