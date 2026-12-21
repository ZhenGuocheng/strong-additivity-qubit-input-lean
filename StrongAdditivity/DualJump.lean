import StrongAdditivity.ComparisonErrors

/-! # Exchanging the two sides of an action and its residual -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

omit [DecidableEq A] [DecidableEq I] in
theorem dual_mass (D T : I → CMatrix A) :
    tupleMass (adjBlocks T - adjBlocks D) = tupleMass (D - T) := by
  have he : adjBlocks T - adjBlocks D = adjBlocks (T-D) := by
    funext i
    simp only [Pi.sub_apply,adjBlocks,conjTranspose_sub]
  rw [he,tupleMass_adj,mass_sub_symm]

omit [DecidableEq A] in
theorem HS_neg (V : CMatrix A) : HS (-V) = HS V := by
  rw [HS_sqrt,HS_sqrt,hsSq,hsSq,conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg]

omit [DecidableEq A] in
theorem HS_sub_comm {F : Type} [Fintype F] (X Y : Matrix A F ℂ) : HS (X-Y) = HS (Y-X) := by
  open scoped Matrix.Norms.Frobenius in exact norm_sub_rev X Y

theorem GainMap.adj_rightLog (S : GainMap I) (Y D : I → CMatrix A) :
    S.adj.rightLog (adjBlocks Y) (adjBlocks D) = (S.leftLog Y D)ᴴ := by
  have hu := S.adj.adj_leftLog (adjBlocks Y) (adjBlocks D)
  rw [adjBlocks_adj,adjBlocks_adj] at hu
  have hv : S.leftLog Y D = (S.adj.rightLog (adjBlocks Y) (adjBlocks D))ᴴ := by
    unfold leftLog at hu ⊢
    dsimp only [adj] at hu
    rw [adjBlocks_adj] at hu
    exact hu
  rw [hv]
  exact (conjTranspose_conjTranspose _).symm

theorem GainMap.dual_jump (S : GainMap I) (Y D T : I → CMatrix A) :
    HS (S.jump (adjBlocks Y) (adjBlocks T) (adjBlocks D)) = HS (S.adj.jump Y D T) := by
  have hl := S.adj_leftLog (adjBlocks Y) (adjBlocks T)
  have hr := S.adj_rightLog (adjBlocks Y) (adjBlocks D)
  rw [adjBlocks_adj,adjBlocks_adj] at hl hr
  rw [jump,jump,hl,hr]
  change _ = HS ((S.rightLog (adjBlocks Y) (adjBlocks T))ᴴ -
    (S.leftLog (adjBlocks Y) (adjBlocks D))ᴴ)
  rw [← conjTranspose_sub,HS_adj,HS_sub_comm]

end StrongAdditivity
