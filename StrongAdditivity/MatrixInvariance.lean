import StrongAdditivity.SixSigns
import StrongAdditivity.Phases

/-! # Invariance of normalized matrix entropy under scaling and row phases -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F]

omit [DecidableEq D] in
theorem hsSq_scale (X : Matrix D F ℂ) (c : ℂ) :
    hsSq (c • X) = Complex.normSq c * hsSq X := by
  rw [← HS_sq, HS_smul_complex, mul_pow, HS_sq, Complex.normSq_eq_norm_sq]

theorem matrixEntropy_scale (X : Matrix D F ℂ) {c : ℂ} (hc : c ≠ 0) :
    matrixEntropy (c • X) = matrixEntropy X := by
  have hn : Complex.normSq c ≠ 0 := (Complex.normSq_pos.mpr hc).ne'
  have hi : (hsInner X X).re = hsSq X := (ip_self X).trans (HS_sq X)
  rw [matrixEntropy, matrixEntropy, hsSq_scale, G_smul, phi_mul, hi,
    add_sub_add_left_eq_sub, ← mul_sub, mul_div_mul_left _ _ hn]

variable [DecidableEq F]

theorem matrixEntropy_row_phase (X : Matrix D F ℂ) (u : D → ℂ)
    (hu : ∀ i, star (u i) * u i = 1) :
    matrixEntropy (diagonal u * X) = matrixEntropy X := by
  have he : (diagonal u)ᴴ * diagonal u = 1 := (phaseIso u hu).isometry
  have ht : hsSq (diagonal u * X) = hsSq X := by
    rw [hsSq,hsSq,Matrix.trace_mul_comm,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (diagonal u),he,Matrix.one_mul,Matrix.trace_mul_comm]
  rw [matrixEntropy,ht,G_left X _ he,matrixEntropy]

theorem six_blocks_row_phase (Z : Matrix (Tri × D) (Tri × F) ℂ)
    (hz : ∀ i, blockAt Z i i = 0) (hu : HS Z = 1)
    (L : Matrix Tri Tri ℝ) (hm : ∀ i j, |L i j| = HS (blockAt Z i j))
    (hs : ∀ i k j, i ≠ k → i ≠ j → k ≠ j → L i j * L k j ≤ 0)
    (u : Tri → ℂ) (h : ∀ i, star (u i) * u i = 1) :
    matrixEntropy (diagonal u * complexify L) +
      ∑ s, HS (offBlocks Z s) ^ 2 * matrixEntropy (offBlocks Z s) ≤ matrixEntropy Z := by
  rw [matrixEntropy_row_phase _ _ h]
  exact six_blocks Z hz hu L hm hs

end StrongAdditivity
