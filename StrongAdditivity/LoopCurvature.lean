import StrongAdditivity.LoopSign
import StrongAdditivity.TaylorStep

/-! # The second derivative and Taylor estimate for a shifted loop -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open IntegralProbe Frequency
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X P Q : CMatrix A} {s t : ℝ}

def curvatureCost (X P : CMatrix A) :=
  HS (relativeLink X X P * leftRoot X)^2 + HS (relativeLink X X Pᴴ * leftRoot X)^2

theorem cell_adjoint (X P : CMatrix A) (i j : A) :
    cellMass X X Pᴴ j i = cellMass X X P i j := by
  rw [cellMass,between_adj,Matrix.conjTranspose_apply,Complex.star_def,Complex.normSq_conj]
  rfl

theorem second_weight (hx : IsUnit X) (P : CMatrix A) :
    (∑ i, ∑ j, |loopCoeff X P i j| * (logGap X X i j)^2) ≤ curvatureCost X P := by
  rw [curvatureCost,← cell_total X X,← cell_total X X,
    Finset.sum_comm (f := fun i j => cellMass X X (relativeLink X X Pᴴ * leftRoot X) i j)]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [cell_right hx,cell_right hx]
  have he := cell_balance hx hx Pᴴ j i
  rw [cell_adjoint] at he
  exact weighted_log_sq (eig_pos hx i) (eig_pos hx j) (Complex.normSq_nonneg _)
    (Complex.normSq_nonneg _) (Complex.normSq_nonneg _) (cell_balance hx hx P i j) he

theorem second_upper (hx : IsUnit X) (P : CMatrix A) (s : ℝ) :
    ‖loopSeries X (spin X (spin X (amplitude X P))) s‖ ≤ curvatureCost X P := by
  apply (second_norm _ _ _).trans
  simpa only [amplitude,Complex.norm_real,Real.norm_eq_abs] using second_weight hx P

theorem commroot_step (hx : IsUnit X) (P : CMatrix A) (hs : 0 < s) :
    HS (commMat (leftRoot X) P)^2 ≤ curvatureCost X P * s +
      (‖loopTrace X P s‖ + ‖loopTrace X P 0‖) * s⁻¹ := by
  have he := taylor_step (deriv_series X (amplitude X P))
    (deriv_series X (spin X (amplitude X P))) (second_upper hx P) hs.le
  rw [trace_series] at he
  apply le_of_mul_le_mul_right _ hs
  rw [add_mul,mul_assoc _ s⁻¹ s,inv_mul_cancel₀ hs.ne',mul_one]
  nlinarith only [he,mul_le_mul_of_nonneg_left (first_lower hx P) hs.le,
    mul_nonneg (sq_nonneg (HS (commMat (leftRoot X) P))) hs.le]

end StrongAdditivity
