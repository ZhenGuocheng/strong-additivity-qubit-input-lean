import StrongAdditivity.LinkCommutator

/-! # Hilbert–Schmidt form of a double commutator -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A : Type} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem ip_double (X L J : CMatrix A) :
    ip X ((J * Lᴴ - Lᴴ * J) * X) = ip (commMat (X * Xᴴ) L) J := by
  rw [Matrix.sub_mul,ip_sub,ip_comm _ (J * Lᴴ * X),ip_comm _ (Lᴴ * J * X),
    Matrix.mul_assoc J,ip_right,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    ip_right,ip_left,Matrix.conjTranspose_conjTranspose,commMat,ip_comm _ J,ip_sub]
  simp only [Matrix.mul_assoc]

theorem frame_ip (U : BasisU A) (X Y : CMatrix A) :
    ip (inFrame U X) (inFrame U Y) = ip X Y := by
  rw [ip,hsInner,← inFrame_adjoint,← inFrame_mul,inFrame_trace]
  rfl

theorem commMat_frame (U : BasisU A) (X Y : CMatrix A) :
    inFrame U (commMat X Y) = commMat (inFrame U X) (inFrame U Y) := by
  rw [commMat,commMat,inFrame_sub,inFrame_mul,inFrame_mul]

theorem commMat_diag (a : A → ℝ) (M : CMatrix A) (i j : A) :
    commMat (realDiag a) M i j = ((a i - a j : ℝ) : ℂ) * M i j := by
  simp only [commMat,Matrix.sub_apply,realDiag,Matrix.diagonal_mul,Matrix.mul_diagonal]
  push_cast
  ring

theorem ip_diag_comm (a b : A → ℝ) (M : CMatrix A) :
    ip (commMat (realDiag a) M) (commMat (realDiag b) M) =
      ∑ i, ∑ j, (a i-a j) * (b i-b j) * Complex.normSq (M i j) := by
  rw [ip,hsInner_apply]
  simp only [Complex.re_sum,commMat_diag,star_mul,Complex.star_def,Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he (x y : ℝ) (z : ℂ) :
      (starRingEnd ℂ) z * (x : ℂ) * ((y : ℂ) * z) =
        ((x*y : ℝ) : ℂ) * (z * (starRingEnd ℂ) z) := by push_cast; ring
  rw [he,Complex.mul_conj,← Complex.ofReal_mul,Complex.ofReal_re]

end StrongAdditivity
