import StrongAdditivity.SpectralProjection
import StrongAdditivity.Blocks

/-! # The Hilbert–Schmidt norm and its real scalar product -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Matrix.Norms.Frobenius

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C]

def HS (X : Matrix A B ℂ) : ℝ := ‖X‖

def ip (X Y : Matrix A B ℂ) : ℝ := (hsInner X Y).re

theorem HS_nonneg (X : Matrix A B ℂ) : 0 ≤ HS X := norm_nonneg X

theorem HS_sq (X : Matrix A B ℂ) : HS X ^ 2 = hsSq X := by
  rw [HS, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity), hsSq_sum]
  simp only [Real.rpow_two, Complex.normSq_eq_norm_sq]

theorem HS_sqrt (X : Matrix A B ℂ) : HS X = √(hsSq X) := by
  rw [← HS_sq, Real.sqrt_sq (HS_nonneg _)]

theorem HS_add (X Y : Matrix A B ℂ) : HS (X + Y) ≤ HS X + HS Y := norm_add_le X Y

theorem HS_sub (X Y : Matrix A B ℂ) : HS (X - Y) ≤ HS X + HS Y := norm_sub_le X Y

theorem HS_triangle (X Y Z : Matrix A B ℂ) :
    HS (X - Z) ≤ HS (X - Y) + HS (Y - Z) := norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem HS_abs (X Y : Matrix A B ℂ) : |HS X - HS Y| ≤ HS (X - Y) :=
  abs_norm_sub_norm_le X Y

@[simp] theorem HS_adj (X : Matrix A B ℂ) : HS Xᴴ = HS X :=
  Matrix.frobenius_norm_conjTranspose X

@[simp] theorem HS_zero : HS (0 : Matrix A B ℂ) = 0 := norm_zero

theorem HS_smul (r : ℝ) (X : Matrix A B ℂ) : HS (r • X) = |r| * HS X := norm_smul r X

theorem HS_smul_complex (r : ℂ) (X : Matrix A B ℂ) : HS (r • X) = ‖r‖ * HS X := norm_smul r X

theorem HS_sum {I : Type} [Fintype I] (f : I → Matrix A B ℂ) :
    HS (∑ i, f i) ≤ ∑ i, HS (f i) := norm_sum_le _ _

theorem HS_zero_iff (X : Matrix A B ℂ) : HS X = 0 ↔ X = 0 := norm_eq_zero

theorem ip_self (X : Matrix A B ℂ) : ip X X = HS X ^ 2 := by
  rw [HS_sq, hsSq, ip, hsInner, Matrix.trace_mul_comm]

theorem ip_comm (X Y : Matrix A B ℂ) : ip X Y = ip Y X := by
  simpa [ip, hsInner] using congrArg Complex.re (Matrix.trace_conjTranspose (Yᴴ * X))

theorem ip_add (X Y Z : Matrix A B ℂ) : ip X (Y + Z) = ip X Y + ip X Z := by
  simp [ip, hsInner, Matrix.mul_add]

theorem ip_sub (X Y Z : Matrix A B ℂ) : ip X (Y - Z) = ip X Y - ip X Z := by
  simp [ip, hsInner, Matrix.mul_sub]

theorem ip_smul (X Y : Matrix A B ℂ) (c : ℝ) : ip X (c • Y) = c * ip X Y := by
  simp [ip, hsInner, Matrix.mul_smul]

theorem ip_left (L : Matrix C A ℂ) (X : Matrix A B ℂ) (Y : Matrix C B ℂ) :
    ip (L * X) Y = ip X (Lᴴ * Y) := by
  rw [ip, ip, hsInner, hsInner, Matrix.conjTranspose_mul, Matrix.mul_assoc]

theorem ip_right (R : Matrix B C ℂ) (X : Matrix A B ℂ) (Y : Matrix A C ℂ) :
    ip (X * R) Y = ip X (Y * Rᴴ) := by
  rw [ip, ip, hsInner, hsInner, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem ip_bound (X Y : Matrix A B ℂ) : |ip X Y| ≤ HS X * HS Y := by
  by_cases h : Y = 0
  · simp [h, ip, hsInner]
  have hy : 0 < HS Y := lt_of_le_of_ne (HS_nonneg _) (Ne.symm (mt (HS_zero_iff _).mp h))
  let c := ip X Y / (HS Y) ^ 2
  have hp := sq_nonneg (HS (X - c • Y))
  rw [← ip_self, ip_sub, ip_smul, ip_comm _ X, ip_sub, ip_smul, ip_self,
    ip_comm (X - c • Y) Y, ip_sub, ip_smul, ip_comm Y X, ip_self] at hp
  unfold c at hp
  field_simp at hp
  apply le_of_sq_le_sq _ (mul_nonneg (HS_nonneg _) hy.le)
  rw [sq_abs, mul_pow]
  nlinarith

end StrongAdditivity
