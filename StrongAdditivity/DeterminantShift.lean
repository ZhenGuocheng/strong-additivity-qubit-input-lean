import StrongAdditivity.Frame
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Determinants of positive shifts in a spectral basis -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A}
    {U : BasisU A} {d : A → ℝ} {t : ℝ}

theorem det_basis (U : BasisU A) (X : CMatrix A) : (inFrame U X).det = X.det := by
  rw [inFrame,Matrix.det_mul,Matrix.det_mul,mul_comm _ (Matrix.det _),
    ← mul_assoc,← Matrix.det_mul,U.2.2,Matrix.det_one,one_mul]

theorem det_shift (he : inFrame U X = realDiag d) (t : ℝ) :
    (X + t • (1 : CMatrix A)).det.re = ∏ i, (t + d i) := by
  have hf : inFrame U (X + t • (1 : CMatrix A)) = realDiag (fun i => t + d i) := by
    rw [inFrame_add,he,inFrame_smul,inFrame_one]
    ext i j
    by_cases h : i = j <;> simp [h,realDiag,Complex.real_smul,add_comm]
  rw [← det_basis U,hf,realDiag,det_diagonal,← Complex.ofReal_prod,Complex.ofReal_re]

theorem det_shift_pos (hx : 0 ≤ X) (ht : 0 < t) :
    0 < (X + t • (1 : CMatrix A)).det.re := by
  have h := nonneg_iff_posSemidef.mp hx
  rw [det_shift (hermitian_frame h.isHermitian)]
  exact Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg ht (h.eigenvalues_nonneg _)

theorem diag_trace (he : inFrame U X = realDiag d) : X.trace.re = ∑ i, d i := by
  rw [← inFrame_trace U,he]
  simp [realDiag,Matrix.trace,Complex.re_sum]

def matrixKernel (X : CMatrix A) (t : ℝ) :=
  X.trace.re / (1+t) - (Real.log (X + t • (1 : CMatrix A)).det.re -
    Fintype.card A * Real.log t)

end Six

end StrongAdditivity
