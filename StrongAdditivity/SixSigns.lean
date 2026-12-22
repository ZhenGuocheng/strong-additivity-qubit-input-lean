import StrongAdditivity.SignedGram
import StrongAdditivity.SixMatrix

/-! # The six-block inequality for every admissible real sign assignment -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem signed_entropy (p : Law Slot) (L : Matrix Tri Tri ℝ) (h : ColumnSigns L p.weight) :
    matrixEntropy (complexify L) = signal sixIso.outputChannel (signedRoot p) := by
  have he := h.energy p.nonneg
  rw [p.sum] at he
  rw [matrixEntropy_unit _ he,h.G_eq,signedArray_ket,signal_eq_ent]
  change -G (coeff (liftKet sixIso (signedRoot p)).amp) = _
  rw [G_unit,neg_neg]

theorem six_blocks_tuple (Y : Slot → Matrix D F ℂ) (hy : tupleMass Y = 1)
    (L : Matrix Tri Tri ℝ) (hl : ColumnSigns L (fun i => hsSq (Y i))) :
    matrixEntropy (complexify L) + ∑ i, hsSq (Y i) * matrixEntropy (Y i) ≤
      matrixEntropy (combine (columns sixIso) Y) := by
  let y := pack Y hy
  have hw : blocks y = Y := rfl
  have hp : (outcome y).weight = fun i => hsSq (Y i) := by
    funext i
    exact (blocks_mass y i).symm
  have he := signed_entropy (outcome y) L (by rw [hp]; exact hl)
  rw [he,matrixEntropy_unit _ ((six_unit_mass Y).trans hy),← hw,G_combine,neg_neg,
    ← measured_matrix_entropy]
  exact six_bound y

/-- Lemma S3 on the original matrix. All six blocks are allowed to be rectangular.
The zero block convention is built into the weighted terms. -/
theorem six_blocks (Z : Matrix (Tri × D) (Tri × F) ℂ)
    (hz : ∀ i, blockAt Z i i = 0) (hu : HS Z = 1)
    (L : Matrix Tri Tri ℝ) (hm : ∀ i j, |L i j| = HS (blockAt Z i j))
    (hs : ∀ i k j, i ≠ k → i ≠ j → k ≠ j → L i j * L k j ≤ 0) :
    matrixEntropy (complexify L) + ∑ s, HS (offBlocks Z s) ^ 2 * matrixEntropy (offBlocks Z s) ≤
      matrixEntropy Z := by
  have hy : tupleMass (offBlocks Z) = 1 := by
    rw [← six_unit_mass,assemble_six Z hz,← HS_sq,hu,one_pow]
  have hd (i : Tri) : L i i = 0 := by
    apply abs_eq_zero.mp
    rw [hm,hz,HS_zero]
  have hl : ColumnSigns L (fun i => hsSq (offBlocks Z i)) := by
    refine ⟨hd,?_,?_⟩
    · intro s
      rw [hm,HS_sqrt]
      rfl
    · intro i k j hik
      by_cases hi : i = j
      · subst i
        rw [hd,zero_mul]
      by_cases hk : k = j
      · subst k
        rw [hd,mul_zero]
      exact hs i k j hik hi hk
  have h := six_blocks_tuple _ hy L hl
  rw [assemble_six Z hz] at h
  simpa only [HS_sq] using h

end StrongAdditivity
