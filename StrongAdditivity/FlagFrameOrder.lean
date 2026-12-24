import StrongAdditivity.FrameGram

/-! # Lower bounds through a rectangular coefficient frame -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace CoefficientFrame
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {a : ℝ}

omit [Fintype B] in
theorem wide_mono {X Y : CMatrix E} (h : X ≤ Y) (T : Matrix B E ℂ) :
    T * X * Tᴴ ≤ T * Y * Tᴴ := by
  classical
  let Z := CFC.sqrt (Y-X)
  have hs : Z.IsHermitian := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  have hh : Z * Z = Y-X := CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr h)
  have hp := wide_gram_nonneg (T * Z)
  rw [Matrix.conjTranspose_mul,hs.eq,← Matrix.mul_assoc,Matrix.mul_assoc T Z Z,hh,
    Matrix.mul_sub,Matrix.sub_mul] at hp
  exact sub_nonneg.mp hp

omit [Fintype B] in
theorem gram_floor [Fintype F] [DecidableEq F] (T : Matrix B ((Σ i, A i) × F) ℂ)
    (Q : Matrix E (Σ i, A i) ℂ) (hq : a • (1:CMatrix (Σ i, A i)) ≤ Qᴴ * Q) :
    a • (T * Tᴴ) ≤ T * (Q ⊗ₖ (1:CMatrix F))ᴴ * (T * (Q ⊗ₖ (1:CMatrix F))ᴴ)ᴴ := by
  have ht := tensor_mono_right (P := (1 : CMatrix F)) zero_le_one hq
  have hu := wide_mono ht T
  rw [Matrix.smul_kronecker,Matrix.one_kronecker_one,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul] at hu
  have he := Matrix.mul_kronecker_mul Qᴴ Q (1:CMatrix F) (1:CMatrix F)
  rw [Matrix.one_mul] at he
  rw [he] at hu
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,Matrix.mul_assoc] using hu

omit [Fintype B] in
theorem restriction [Fintype F] (T : Matrix B E ℂ) (J : Matrix E F ℂ) [DecidableEq F]
    (hj : Jᴴ * J = 1) :
    T * J * (T * J)ᴴ ≤ T * Tᴴ := by
  have hp : (J * Jᴴ)ᴴ = J * Jᴴ := by rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  have hh : J * Jᴴ * (J * Jᴴ) = J * Jᴴ := by
    rw [← Matrix.mul_assoc,Matrix.mul_assoc J Jᴴ J,hj,Matrix.mul_one]
  have h := projection_shrink T _ hp hh
  rw [Matrix.conjTranspose_mul,hp,← Matrix.mul_assoc,Matrix.mul_assoc T (J * Jᴴ),hh] at h
  rwa [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc T J Jᴴ]

end CoefficientFrame

end StrongAdditivity
