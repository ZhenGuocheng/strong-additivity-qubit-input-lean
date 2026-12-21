import StrongAdditivity.Frame

/-! # A weighted Hilbert–Schmidt inequality from a square completion -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped ComplexOrder MatrixOrder

variable {A B : Type} [Fintype A] [Fintype B]

def hsSq (G : Matrix A B ℂ) := (G * Gᴴ).trace.re

theorem hsSq_sum (G : Matrix A B ℂ) :
    hsSq G = ∑ i, ∑ j, Complex.normSq (G i j) := by
  simp only [hsSq, Matrix.trace, diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj, Complex.re_sum, Complex.ofReal_re]

theorem hsSq_nonneg (G : Matrix A B ℂ) : 0 ≤ hsSq G := by
  rw [hsSq_sum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

variable [DecidableEq A]

def spectralEnergy (U : BasisU A) (d : A → ℝ) (M : CMatrix A) :=
  ∑ i, ∑ j, Complex.normSq (inFrame U M i j) / d j

def rightSolve (U : BasisU A) (d : A → ℝ) (M : CMatrix A) :=
  outFrame U (inFrame U M * realDiag (fun j => (d j)⁻¹))

theorem rightSolve_mul {P : CMatrix A} {U : BasisU A} {d : A → ℝ}
    (hs : inFrame U P = realDiag d) (hd : ∀ i, 0 < d i) (M : CMatrix A) :
    rightSolve U d M * P = M := by
  suffices h : inFrame U (rightSolve U d M * P) = inFrame U M from by
    rw [← out_in_frame U (rightSolve _ _ _ * P), h, out_in_frame]
  rw [inFrame_mul, hs, rightSolve, in_out_frame]
  ext i j
  rw [realDiag, realDiag, Matrix.mul_diagonal, Matrix.mul_diagonal, mul_assoc,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (hd j).ne', Complex.ofReal_one, mul_one]

theorem spectralEnergy_trace (U : BasisU A) (d : A → ℝ) (M : CMatrix A) :
    spectralEnergy U d M = (M * (rightSolve U d M)ᴴ).trace.re := by
  rw [← inFrame_trace U, inFrame_mul, inFrame_adjoint, rightSolve, in_out_frame,
    Matrix.trace, Complex.re_sum, spectralEnergy]
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_apply, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.conjTranspose_apply, realDiag, Matrix.mul_diagonal, star_mul',
    Complex.star_def, Complex.conj_ofReal, ← mul_assoc,
    Complex.mul_conj, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv]

theorem regularized_projection (X G : Matrix A B ℂ) (L : CMatrix A)
    {ε : ℝ} (hε : 0 ≤ ε) (he : L * (X * Xᴴ + ε • (1 : CMatrix A)) = G * Xᴴ) :
    (G * Xᴴ * Lᴴ).trace.re ≤ hsSq G := by
  have h1 := congrArg (fun Z : CMatrix A => (Z * Lᴴ).trace.re) he
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, Complex.add_re, Complex.smul_re,
    smul_eq_mul, ← Matrix.mul_assoc] at h1
  have h2 := hsSq_nonneg (G - L * X)
  have h3 : (L * X * Gᴴ).trace.re = (G * Xᴴ * Lᴴ).trace.re := by
    simpa [Matrix.mul_assoc] using
      congrArg Complex.re (Matrix.trace_conjTranspose (G * Xᴴ * Lᴴ))
  simp only [hsSq, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, ← Matrix.mul_assoc, h3] at h2
  unfold hsSq
  linarith [show 0 ≤ ε * (L * Lᴴ).trace.re from mul_nonneg hε (hsSq_nonneg L)]

theorem spectralEnergy_le (X G : Matrix A B ℂ) {ε : ℝ} (hε : 0 ≤ ε)
    {U : BasisU A} {d : A → ℝ} (hs : inFrame U (X * Xᴴ + ε • (1 : CMatrix A)) = realDiag d)
    (hd : ∀ i, 0 < d i) : spectralEnergy U d (G * Xᴴ) ≤ hsSq G := by
  rw [spectralEnergy_trace]
  exact regularized_projection X G _ hε (rightSolve_mul hs hd _)

end StrongAdditivity
