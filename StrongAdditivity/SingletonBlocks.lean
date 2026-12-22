import StrongAdditivity.MatrixInvariance
import StrongAdditivity.TrialCombine

/-! # Scalar blocks as one-by-one matrices -/

noncomputable section
namespace StrongAdditivity.SignExample
open QIT Matrix

def withUnit : Tri ≃ Tri × Unit where
  toFun i := (i,())
  invFun i := i.1
  left_inv _ := rfl
  right_inv _ := rfl

def single (X : CMatrix Tri) :=
  (shuffleIso withUnit).matrix * X * (shuffleIso withUnit).matrixᴴ

theorem single_entry (X : CMatrix Tri) (i j : Tri) :
    single X (i,()) (j,()) = X i j := shuffle_apply withUnit withUnit X i j

theorem single_hsSq (X : CMatrix Tri) : hsSq (single X) = hsSq X := by
  rw [← HS_sq,← HS_sq,← ip_self,← ip_self,ip,ip,single,hsInner_isometries]

theorem single_entropy (X : CMatrix Tri) : matrixEntropy (single X) = matrixEntropy X := by
  rw [matrixEntropy,single_hsSq,single,G_isometries,matrixEntropy]

theorem scalar_mass (X : CMatrix Unit) : hsSq X = Complex.normSq (X () ()) := by
  simp [hsSq_sum]

theorem scalar_zero (X : CMatrix Unit) : matrixEntropy X = 0 := by
  have he : X = diagonal (fun _ => X () ()) := by
    ext i j
    cases i
    cases j
    simp
  have hg := G_diagonal (fun _ : Unit => X () ())
  rw [← he] at hg
  simp [matrixEntropy,scalar_mass,hg]

theorem scalar_hs (X : CMatrix Tri) (i j : Tri) :
    HS (blockAt (single X) i j) = ‖X i j‖ := by
  rw [HS_sqrt,scalar_mass]
  change Real.sqrt (Complex.normSq (single X (i,()) (j,()))) = _
  rw [single_entry,Complex.normSq_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

theorem scalar_terms (X : CMatrix Tri) :
    ∑ s, HS (offBlocks (single X) s) ^ 2 * matrixEntropy (offBlocks (single X) s) = 0 := by
  simp [scalar_zero]

end StrongAdditivity.SignExample
