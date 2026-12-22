import StrongAdditivity.LoopTrace
import StrongAdditivity.LoopSeries
import StrongAdditivity.LogSquare

/-! # The sign of the first derivative and the square root commutator -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open IntegralProbe Frequency
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X P Q : CMatrix A} {s t : ℝ}

def amplitude (X P : CMatrix A) (i j : A) : ℂ := loopCoeff X P i j

theorem trace_series (X P : CMatrix A) : loopSeries X (amplitude X P) = loopTrace X P :=
  funext fun s => (loop_formula X P s).symm

theorem first_sign (X P : CMatrix A) :
    (Complex.I * loopSeries X (spin X (amplitude X P)) 0).re =
      ∑ i, ∑ j, loopCoeff X P i j * logGap X X i j := by
  simp only [loopSeries,Finset.mul_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he (a b : ℝ) :
      Complex.I * ((a:ℂ) * (-Complex.I * (b:ℂ)) * wave (-(0:ℝ)) b) = ↑(a*b) := by
    simp only [wave,neg_zero,zero_mul,Complex.ofReal_zero,mul_zero,Complex.exp_zero,
      mul_one,Complex.ofReal_mul]
    linear_combination -((a:ℂ) * b) * Complex.I_sq
  rw [spin,amplitude,he,Complex.ofReal_re]

theorem first_lower (hx : IsUnit X) (P : CMatrix A) :
    4 * HS (commMat (leftRoot X) P)^2 ≤ ‖loopSeries X (spin X (amplitude X P)) 0‖ := by
  have h := Complex.re_le_norm (Complex.I * loopSeries X (spin X (amplitude X P)) 0)
  rw [first_sign,norm_mul,Complex.norm_I,one_mul] at h
  apply le_trans _ h
  rw [← ip_self,← frame_ip (eigU X),commMat_frame,eig_root hx,ip_diag_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hi := eig_pos hx i
  have hj := eig_pos hx j
  have hh := log_root_bound (Real.sqrt_pos.mpr hi) (Real.sqrt_pos.mpr hj)
  rw [Real.sq_sqrt hi.le,Real.sq_sqrt hj.le] at hh
  rw [loopCoeff,logGap,mul_right_comm _ (cellMass _ _ _ _ _),← sq,← mul_assoc 4]
  exact mul_le_mul_of_nonneg_right hh (Complex.normSq_nonneg _)

end StrongAdditivity
