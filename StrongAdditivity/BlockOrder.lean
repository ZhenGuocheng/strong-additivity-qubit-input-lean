import StrongAdditivity.TensorFrame
import StrongAdditivity.GramEnvelope
import StrongAdditivity.Blocks
import QIT.States.TraceNorm.Spectral

/-! # A common Gram majorant for an entire block map -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E D F : Type} [Fintype I] [Fintype B] [Fintype E] [Fintype D] [Fintype F]

theorem gram_of_sum (Y : I → Matrix D F ℂ) :
    (∑ i, Y i) * (∑ i, Y i)ᴴ ≤ (Fintype.card I : ℝ) • (∑ i, Y i * (Y i)ᴴ) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    Finset.sum_le_sum (s := Finset.univ) fun j _ => gram_cross_le (Y i) (Y j)
  simp only [Finset.sum_add_distrib] at h
  rw [Finset.sum_comm (f := fun i j => Y j * (Y i)ᴴ)] at h
  simp only [Finset.sum_const, Finset.card_univ, ← Finset.smul_sum] at h
  rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Nat.cast_smul_eq_nsmul]
  simp only [Matrix.mul_sum]
  apply (smul_le_smul_iff_of_pos_left (by norm_num : (0:ℝ) < 2)).mp
  rw [two_smul, two_smul]
  exact h

theorem gram_trace_bound [DecidableEq B] (K : Matrix B E ℂ) :
    K * Kᴴ ≤ hsSq K • (1 : CMatrix B) := by
  have h := State.posSemidef_le_trace_re_smul_one (posSemidef_self_mul_conjTranspose K)
  convert h using 1
  ext i j
  simp only [Matrix.smul_apply, hsSq, Complex.real_smul, smul_eq_mul]

theorem combine_gram_le [DecidableEq B] (K : I → Matrix B E ℂ) (Y : I → Matrix D F ℂ)
    (hb : ∀ i, hsSq (K i) ≤ 1) {P : CMatrix D} (hy : ∀ i, Y i * (Y i)ᴴ ≤ P) :
    combine K Y * (combine K Y)ᴴ ≤
      (1 : CMatrix B) ⊗ₖ ((Fintype.card I : ℝ)^2 • P) := by
  have he (i : I) : (K i ⊗ₖ Y i) * (K i ⊗ₖ Y i)ᴴ ≤ (1 : CMatrix B) ⊗ₖ P := by
    have h : K i * (K i)ᴴ ≤ (1 : CMatrix B) := by
      apply (gram_trace_bound (K i)).trans
      exact (smul_le_smul_of_nonneg_right (hb i) zero_le_one).trans_eq (one_smul _ _)
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    exact (tensor_mono_right (posSemidef_self_mul_conjTranspose _).nonneg h).trans
      (tensor_mono_left zero_le_one (hy i))
  apply (gram_of_sum fun i => K i ⊗ₖ Y i).trans
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ] at h
  rw [Matrix.kronecker_smul, sq, mul_smul]
  exact smul_le_smul_of_nonneg_left h (by positivity)

end StrongAdditivity
