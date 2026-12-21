import StrongAdditivity.BlockCostLine

/-! # Swapping the two sides of every block -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder Kronecker

variable {I B E D F : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]
    [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

theorem g_transpose {X : CMatrix D} (hx : X.IsHermitian) : g Xᵀ = g X := by
  let U := hx.eigenvectorUnitary
  let d := hx.eigenvalues
  have h : X = (U : CMatrix D) * realDiag d * star (U : CMatrix D) := by
    exact (out_in_frame U X).symm.trans (congrArg (outFrame U) (hermitian_frame hx))
  let V : BasisU D := ⟨(U : CMatrix D).map star, Matrix.map_star_mem_unitaryGroup_iff.mpr U.2⟩
  have ht : Xᵀ = (V : CMatrix D) * realDiag d * star (V : CMatrix D) := by
    have ea : star (V : CMatrix D) = (U : CMatrix D)ᵀ := by
      ext i j
      change star (star ((U : CMatrix D) j i)) = _
      exact star_star _
    rw [h, Matrix.transpose_mul, Matrix.transpose_mul, ← Matrix.mul_assoc,
      realDiag, Matrix.diagonal_transpose, ea]
    rfl
  rw [ht, g_spectral hx]
  exact g_of_spectrum V d

theorem G_adj (Y : Matrix D F ℂ) : G Yᴴ = G Y := by
  rw [← G_transpose Y, G, G, Matrix.conjTranspose_conjTranspose]
  rw [← g_transpose (posSemidef_conjTranspose_mul_self Y).isHermitian, Matrix.transpose_mul]
  rfl

def adjBlocks (Y : I → Matrix D F ℂ) (i : I) := (Y i)ᴴ

omit [Fintype I] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] in
@[simp] theorem adjBlocks_adj (Y : I → Matrix D F ℂ) : adjBlocks (adjBlocks Y) = Y := by
  funext i
  exact Matrix.conjTranspose_conjTranspose _

omit [DecidableEq D] [DecidableEq F] in
theorem tupleMass_adj (Y : I → Matrix D F ℂ) : tupleMass (adjBlocks Y) = tupleMass Y := by
  simp only [tupleMass,adjBlocks,hsInner_adj]

omit [DecidableEq D] [DecidableEq F] in
theorem blockCost_adj (C : CMatrix I) (Y : I → Matrix D F ℂ) :
    blockCost Cᵀ (adjBlocks Y) = blockCost C Y := by
  simp only [blockCost,adjBlocks,Matrix.transpose_apply,hsInner_adj]
  rw [Finset.sum_comm]

omit [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E] in
theorem combine_adj (K : I → Matrix B E ℂ) (Y : I → Matrix D F ℂ) :
    combine (adjBlocks K) (adjBlocks Y) = (combine K Y)ᴴ := by
  simp only [combine_tensor, adjBlocks, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker]

theorem J₀_adj (K : I → Matrix B E ℂ) (C : CMatrix I) (Y : I → Matrix D F ℂ) :
    J₀ (adjBlocks K) Cᵀ (adjBlocks Y) = J₀ K C Y := by
  rw [J₀, J₀, combine_adj, blockCost_adj, G_adj]
  simp only [adjBlocks,G_adj]

end StrongAdditivity
