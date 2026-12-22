import StrongAdditivity.ThinFactor
import StrongAdditivity.PolynomialSpectrum
import QIT.States.TraceNorm.Distance

/-! # The full trace norm from real spectral coordinates -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Reflection
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]

theorem traceNorm_frame {M : CMatrix A} {U : BasisU A} {d : A → ℝ}
    (h : inFrame U M = realDiag d) : traceNorm M = ∑ i, |d i| := by
  have hg : inFrame U (Mᴴ * M) = realDiag (fun i => d i ^ 2) := by
    rw [inFrame_mul,inFrame_adjoint,h,realDiag_adjoint,realDiag_mul]
    simp only [sq]
  have hp := (Matrix.posSemidef_conjTranspose_mul_self M).nonneg
  rw [traceNorm,psdSqrt,CFC.sqrt_eq_rpow,CFC.rpow_eq_cfc_real hp,
    ← inFrame_trace U,frame_cfc hg]
  simp only [realDiag,Matrix.trace_diagonal,Complex.re_sum,Complex.ofReal_re,
    ← Real.sqrt_eq_rpow,Real.sqrt_sq_eq_abs]

theorem traceNorm_diagonal (d : A → ℝ) : traceNorm (realDiag d) = ∑ i, |d i| :=
  traceNorm_frame (U := 1) (by simp [inFrame])

theorem traceNorm_shift {M : CMatrix A} (h : M.IsHermitian) (c : ℝ) :
    traceNorm (M - (c : ℂ) • (1 : CMatrix A)) = spectralSum M (fun z => |z.re - c|) := by
  have he : inFrame h.eigenvectorUnitary (M - (c : ℂ) • (1 : CMatrix A)) =
      realDiag (fun i => h.eigenvalues i - c) := by
    rw [inFrame_sub,hermitian_frame h,inFrame_smul,inFrame_one]
    ext i j
    by_cases hij : i = j <;> simp [realDiag,hij]
  rw [traceNorm_frame he,spectral_h h]
  simp only [Complex.ofReal_re]

theorem traceNorm_sub_diag (d e : A → ℝ) :
    traceNorm (realDiag d - realDiag e) = ∑ i, |d i - e i| := by
  have he : realDiag d - realDiag e = realDiag (fun i => d i - e i) := by
    ext i j
    by_cases hij : i = j <;> simp [realDiag,hij]
  rw [he,traceNorm_diagonal]

end StrongAdditivity
