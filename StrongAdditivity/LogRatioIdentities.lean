import StrongAdditivity.WeightedGap

/-! # The two weights in the logarithmic estimate in Section S6 -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Real

theorem weighted_log_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (x+y) * min 1 (log (x/y)^2) ≤ 32 * (√x-√y)^2 := by
  rw [log_div hx.ne' hy.ne']
  linarith only [weighted_gap_left hx hy,weighted_gap_right hx hy]

open Frequency

/-- Both weights arise by adding the two energies before applying the
pointwise estimate to each matrix entry in the base frame. -/
theorem logEnergy_pair {A : Type} [Fintype A] [DecidableEq A]
    {U : BasisU A} {r : A → ℝ} {H : CMatrix A} (hr : ∀ i, 0 < r i)
    (he : inFrame U H = realDiag (fun i => √(r i))) (X : CMatrix A) :
    logEnergy U (fun i => log (r i)) (X * H) + logEnergy U (fun i => log (r i)) (H * X) ≤
      32 * HS (commMat H X)^2 := by
  rw [comm_sq_frame U X he]
  simp only [logEnergy,← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [inFrame_mul,inFrame_mul,he,realDiag,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_ofReal,
    Real.mul_self_sqrt (hr i).le,Real.mul_self_sqrt (hr j).le]
  have h := weighted_log_gap (hr i) (hr j)
  rw [log_div (hr i).ne' (hr j).ne'] at h
  linarith only [mul_le_mul_of_nonneg_right h (Complex.normSq_nonneg (inFrame U X i j))]

end StrongAdditivity
