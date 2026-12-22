import StrongAdditivity.TranslatedFlow
import StrongAdditivity.MixedMoments
import StrongAdditivity.CommutatorTrace
import StrongAdditivity.RootWeight

/-! # Trace of the commutator with the reversed and shifted loop -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open IntegralProbe Frequency
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X P Q : CMatrix A} {s t : ℝ}

omit [DecidableEq A] in
theorem hsInner_bound_complex (X Y : CMatrix A) : ‖hsInner X Y‖ ≤ HS X * HS Y := by
  let a := hsInner X Y
  have hh := (le_abs_self _).trans (ip_bound X (star a • Y))
  rw [HS_smul_complex,norm_star] at hh
  have he : ip X (star a • Y) = ‖a‖^2 := by
    rw [ip,hsInner,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    change (star a * a).re = _
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [he] at hh
  by_cases h : a = 0
  · change ‖a‖ ≤ _
    rw [h,norm_zero]
    exact mul_nonneg (HS_nonneg _) (HS_nonneg _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr h)
  rw [← sq,mul_left_comm]
  exact hh

def loopTrace (X P : CMatrix A) (s : ℝ) :=
  ((X*Xᴴ) * commMat P (linkFlow X X Pᴴ s)).trace

theorem loop_trace_bound (X P : CMatrix A) (s : ℝ) :
    ‖loopTrace X P s‖ ≤ HS X * HS (commMat P (linkFlow X X Pᴴ s) * leftRoot X) := by
  rw [leftRoot_hs,loopTrace,Matrix.mul_assoc,Matrix.trace_mul_comm,Matrix.mul_assoc]
  exact hsInner_bound_complex _ _

omit [DecidableEq A] in
theorem trace_bracket (X P Q : CMatrix A) :
    (X * commMat P Q).trace = (commMat X P * Q).trace := by
  rw [commMat,commMat,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,Matrix.trace_sub,
    Matrix.mul_assoc,Matrix.mul_assoc P,Matrix.trace_mul_comm P,Matrix.mul_assoc]

def loopCoeff (X P : CMatrix A) (i j : A) :=
  (eigD X i - eigD X j) * cellMass X X P i j

theorem loop_formula (X P : CMatrix A) (s : ℝ) :
    loopTrace X P s = ∑ i, ∑ j, (loopCoeff X P i j : ℂ) * wave (-s) (logGap X X i j) := by
  rw [loopTrace,trace_bracket,← inFrame_trace (eigU X),inFrame_mul,commMat_frame,eig_frame]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [commMat_diag]
  have he : logGap X X j i = -logGap X X i j := by unfold logGap; ring
  have hw (d : ℝ) : wave s (-d) = wave (-s) d := by simp [wave]
  rw [show inFrame (eigU X) (linkFlow X X Pᴴ s) =
    between (eigU X) (eigU X) (linkFlow X X Pᴴ s) from rfl]
  rw [flow_entry,he,hw,between_adj,Matrix.conjTranspose_apply,loopCoeff,cellMass,
    Complex.ofReal_mul,← Complex.mul_conj,Complex.star_def]
  rw [show inFrame (eigU X) P = between (eigU X) (eigU X) P from rfl]
  ring

end StrongAdditivity
