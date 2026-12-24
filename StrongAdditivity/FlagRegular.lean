import StrongAdditivity.SVDFlag

/-! # Left and right Gram bounds for private flags -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E : Type} [DecidableEq I] [Fintype I] [Fintype B] [Fintype E]
    {K : I → Matrix B E ℂ} {a : ℝ}

omit [Fintype B] in
theorem flag_lower (K : I → Matrix B E ℂ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    GramLowerBound (flagged a K) a := by
  classical
  intro D F _ Y i
  let P := (privateProj i ⊗ₖ (1 : CMatrix E)) ⊗ₖ (1 : CMatrix F)
  have hp : Pᴴ = P := by
    simp only [P,Matrix.conjTranspose_kronecker,private_self,Matrix.conjTranspose_one]
  have hp' : P*P = P := by
    simp only [P,← Matrix.mul_kronecker_mul,private_sq,Matrix.one_mul]
  have he : combine (flagged a K) Y * P =
      ((flagProj a i * privateProj i) ⊗ₖ K i) ⊗ₖ Y i := by
    rw [combine_tensor,Matrix.sum_mul,Finset.sum_eq_single i]
    · simp only [flagged,P,← Matrix.mul_kronecker_mul,Matrix.mul_one]
    · intro j _ h
      simp [flagged,P,← Matrix.mul_kronecker_mul,private_zero a h]
    · simp
  apply le_trans _ (projection_shrink _ P hp hp')
  rw [he]
  simp only [flagged,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_mul,private_self,flag_self,← Matrix.mul_assoc (flagProj a i * privateProj i),
    Matrix.mul_assoc (flagProj a i) (privateProj i) (privateProj i),private_sq,
    private_scale ha,flag_square ha ha',Matrix.smul_kronecker,Matrix.kronecker_smul]
  exact le_rfl

theorem OrthogonalMap.regular_flag (hk : OrthogonalMap K (fun _ => 1)) (ha : 0 < a) (ha' : a ≤ 1) :
    RegularCoefficients (flagged a K) a := by
  refine ⟨ha,hk.flag ha.le ha',CoefficientFrame.flagged_lower K ha.le ha',?_⟩
  have he : adjBlocks (flagged a K) = flagged a (adjBlocks K) := by
    funext i
    rw [adjBlocks,flagged,Matrix.conjTranspose_kronecker,flag_self]
    rfl
  rw [he]
  intro D F _ Y i
  exact CoefficientFrame.flagged_lower (adjBlocks K) ha.le ha' Y i

end StrongAdditivity
