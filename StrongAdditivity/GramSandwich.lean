import StrongAdditivity.TraceOrder
import StrongAdditivity.SpectralProjection

/-! # Order and trace bounds for the inverse of a dominating matrix -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem compression_inverse_le {H X : CMatrix A} (hh : H.PosDef)
    (hx : 0 ≤ X) (he : X ≤ H) : X * H⁻¹ * X ≤ X := by
  let K := H⁻¹ * X
  have hx' := nonneg_iff_posSemidef.mp hx
  have h₁ := (hx'.conjTranspose_mul_mul_same (1-K)).nonneg
  have h₂ := ((nonneg_iff_posSemidef.mp (sub_nonneg.mpr he)).conjTranspose_mul_mul_same K).nonneg
  have ht : H * K = X := by
    rw [show K = H⁻¹ * X from rfl, ← Matrix.mul_assoc, pd_mul_inv hh, one_mul]
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul, one_mul,
    Matrix.mul_sub, mul_one, Matrix.sub_mul] at h₁
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc Kᴴ H, ht] at h₂
  rw [Matrix.mul_assoc]
  apply sub_nonneg.mp
  change 0 ≤ X - X * K
  convert add_nonneg h₁ h₂ using 1
  abel

omit [DecidableEq A] in
theorem trace_mono_re {X H : CMatrix A} (h : X ≤ H) : X.trace.re ≤ H.trace.re := by
  have ht := (nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)).trace_nonneg.1
  simpa only [Matrix.trace_sub, Complex.sub_re, Complex.zero_re, sub_nonneg] using ht

theorem frame_inverse {X : CMatrix A} {U : BasisU A} {d : A → ℝ} (hx : X.PosDef)
    (hs : inFrame U X = realDiag d) (hd : ∀ i, 0 < d i) :
    inFrame U X⁻¹ = realDiag (fun i => (d i)⁻¹) := by
  have he := congrArg (inFrame U) (pd_mul_inv hx)
  rw [inFrame_mul, hs, inFrame_one] at he
  exact (left_inv_eq_right_inv (realDiag_inv d hd) he).symm

omit [DecidableEq A] [DecidableEq B] in
theorem hsSq_left (M : Matrix A B ℂ) (R : CMatrix A) :
    hsSq (R * M) = trPair (Rᴴ * R) (M * Mᴴ) := by
  rw [hsSq, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    trPair]
  simp only [Matrix.mul_assoc]

omit [DecidableEq A] [DecidableEq B] in
theorem hsSq_right (M : Matrix A B ℂ) (R : CMatrix B) :
    hsSq (M * R) = trPair (Mᴴ * M) (R * Rᴴ) := by
  rw [hsSq, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
    trPair]
  simp only [Matrix.mul_assoc]

end StrongAdditivity
