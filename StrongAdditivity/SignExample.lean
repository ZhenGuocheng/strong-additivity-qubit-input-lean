import StrongAdditivity.SignSpectrum
import StrongAdditivity.SingletonBlocks
import StrongAdditivity.QutritFrames

/-! # A normalized example with equality for signed norms and strict failure for absolute values -/

noncomputable section
namespace StrongAdditivity.SignExample
open QIT Matrix

def L : Matrix Tri Tri ℝ := (Real.sqrt 6)⁻¹ • !![0,1,-1; -1,0,1; 1,-1,0]
def Z := single (complexify L)
def positive := L.map abs

theorem signed_eq : complexify L = invRoot 6 • M := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [complexify,L,invRoot,M]

theorem positive_eq : complexify positive = invRoot 6 • P := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [complexify,positive,L,invRoot,P,abs_mul]

theorem zero_diagonal (i : Tri) : blockAt Z i i = 0 := by
  ext x y
  cases x
  cases y
  change single (complexify L) (i,()) (i,()) = 0
  rw [single_entry]
  fin_cases i <;> norm_num [L,complexify]

theorem normalized : HS Z = 1 := by
  rw [HS_sqrt,Z,single_hsSq,signed_eq,hsSq_scale,mass_M]
  have h : Complex.normSq (invRoot 6) = (6 : ℝ)⁻¹ := by
    rw [invRoot,map_inv₀,Complex.normSq_ofReal,← sq,Real.sq_sqrt (by positivity)]
    norm_num
  rw [h]
  norm_num

theorem moduli (i j : Tri) : |L i j| = HS (blockAt Z i j) := by
  rw [Z,scalar_hs]
  simp [complexify]

theorem opposite (i k j : Tri) (h : i ≠ k) (hi : i ≠ j) (hk : k ≠ j) :
    L i j * L k j ≤ 0 := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp_all [L]

theorem equality :
    matrixEntropy (complexify L) + ∑ s, HS (offBlocks Z s) ^ 2 * matrixEntropy (offBlocks Z s) =
      matrixEntropy Z := by
  rw [Z,scalar_terms,single_entropy,add_zero]

theorem all_positive_fails :
    (∀ i j, positive i j = HS (blockAt Z i j)) ∧
    matrixEntropy Z < matrixEntropy (complexify positive) +
      ∑ s, HS (offBlocks Z s) ^ 2 * matrixEntropy (offBlocks Z s) := by
  refine ⟨moduli,?_⟩
  rw [Z,scalar_terms,add_zero,single_entropy,signed_eq,positive_eq,
    matrixEntropy_scale _ (invRoot_ne (by decide)),matrixEntropy_scale _ (invRoot_ne (by decide))]
  exact strict

end StrongAdditivity.SignExample
