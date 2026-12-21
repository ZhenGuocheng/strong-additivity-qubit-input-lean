import StrongAdditivity.LinkPenalty

/-! # Perturbing one block by a Hermitian phase direction -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [Fintype B]

omit [Fintype A] in
theorem gram_step (Y W : Matrix A B ℂ) (t : ℝ) :
    (Y + t • W) * (Y + t • W)ᴴ =
    parabola (Y * Yᴴ) (Y * Wᴴ + W * Yᴴ) (W * Wᴴ) t := by
  simp only [parabola,Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_add, sq]
  abel

omit [Fintype B] in
theorem right_gram_step (Y W : Matrix A B ℂ) (t : ℝ) :
    (Y + t • W)ᴴ * (Y + t • W) =
    parabola (Yᴴ * Y) (Yᴴ * W + Wᴴ * Y) (Wᴴ * W) t := by
  simpa only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_conjTranspose] using gram_step Yᴴ Wᴴ t

def phaseDir (Y : Matrix A B ℂ) (P : CMatrix B) := Complex.I • (Y*P)

variable (Y : Matrix A B ℂ) {P : CMatrix B}

omit [Fintype A] in
theorem phase_left (hp : P.IsHermitian) (t : ℝ) :
    (Y + t • phaseDir Y P) * (Y + t • phaseDir Y P)ᴴ =
      Y*Yᴴ + t^2 • (phaseDir Y P * (phaseDir Y P)ᴴ) := by
  rw [gram_step, parabola]
  have hz : Y * (phaseDir Y P)ᴴ + phaseDir Y P * Yᴴ = 0 := by
    rw [phaseDir, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hp.eq,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, Complex.star_def, Complex.conj_I,
      neg_smul, neg_add_cancel]
  rw [hz,smul_zero,add_zero]

theorem phase_right (hp : P.IsHermitian) (t : ℝ) :
    (Y + t • phaseDir Y P)ᴴ * (Y + t • phaseDir Y P) =
      parabola (Yᴴ*Y) (phaseComm (Yᴴ*Y) P) (P * (Yᴴ*Y) * P) t := by
  rw [right_gram_step]
  have h₁ : Yᴴ * phaseDir Y P + (phaseDir Y P)ᴴ * Y = phaseComm (Yᴴ*Y) P := by
    rw [phaseDir, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hp.eq,
      Matrix.mul_smul, Matrix.smul_mul, phaseComm, Complex.star_def, Complex.conj_I,
      neg_smul, ← sub_eq_add_neg,smul_sub]
    simp only [Matrix.mul_assoc]
  have h₂ : (phaseDir Y P)ᴴ * phaseDir Y P = P * (Yᴴ*Y) * P := by
    rw [phaseDir, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hp.eq, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I,
      neg_neg, one_smul]
    simp only [Matrix.mul_assoc]
  rw [h₁,h₂]

theorem phase_trace (hp : P.IsHermitian) :
    (phaseDir Y P * (phaseDir Y P)ᴴ).trace.re = (P * (Yᴴ*Y) * P).trace.re := by
  rw [Matrix.trace_mul_comm, phaseDir, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, hp.eq,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.conj_I, neg_mul,
    Complex.I_mul_I,neg_neg,one_smul]
  simp only [Matrix.mul_assoc]

variable [DecidableEq B]

omit [Fintype A] in
theorem phase_factor (P : CMatrix B) (t : ℝ) :
    Y + t • phaseDir Y P = Y * (1 + t • (Complex.I • P)) := by
  rw [Matrix.mul_add,Matrix.mul_one,Matrix.mul_smul,Matrix.mul_smul,phaseDir]

theorem phase_preserves {δ : ℝ} (hδ : 0 ≤ δ) (hy : δ • (1 : CMatrix B) ≤ Yᴴ*Y)
    (hp : P.IsHermitian) (t : ℝ) :
    δ • (1 : CMatrix B) ≤ (Y + t • phaseDir Y P)ᴴ * (Y + t • phaseDir Y P) := by
  let R := (1 : CMatrix B) + t • (Complex.I • P)
  have hl : 1 ≤ Rᴴ * R := by
    have he : R = 1 + t • phaseDir (1 : CMatrix B) P := by rw [phaseDir,Matrix.one_mul]
    rw [he,phase_right _ hp, Matrix.conjTranspose_one,Matrix.one_mul,parabola,phaseComm,
      Matrix.one_mul, Matrix.mul_one, sub_self, smul_zero, smul_zero,add_zero]
    exact le_add_of_nonneg_right (smul_nonneg (sq_nonneg t) (by
      simpa only [hp.eq] using (posSemidef_conjTranspose_mul_self P).nonneg))
  have h := conj_mono hy R
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h
  rw [phase_factor, Matrix.conjTranspose_mul]
  refine (smul_le_smul_of_nonneg_left hl hδ).trans (h.trans_eq ?_)
  simp only [Matrix.mul_assoc, R]

omit [Fintype B] in
theorem pd_of_lower {δ : ℝ} (hδ : 0 < δ) {X : CMatrix B} (hx : δ • (1 : CMatrix B) ≤ X) :
    X.PosDef := by
  have h := (PosDef.one.smul hδ).add_posSemidef (nonneg_iff_posSemidef.mp (sub_nonneg.mpr hx))
  rwa [add_sub_cancel] at h

end StrongAdditivity
