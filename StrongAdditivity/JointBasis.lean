import StrongAdditivity.Frame
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

/-! # A common orthonormal eigenbasis for commuting Hermitian matrices -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Module

variable {I A : Type} [Fintype A] [DecidableEq A]

theorem joint_vectors (M : I → CMatrix A) (hm : ∀ i, (M i).IsHermitian)
    (hc : ∀ i k, M i * M k = M k * M i) :
    ∃ (b : OrthonormalBasis A ℂ (EuclideanSpace ℂ A)) (d : I → A → ℂ),
      ∀ i j, M i *ᵥ ⇑(b j) = d i j • ⇑(b j) := by
  classical
  let T : I → Module.End ℂ (EuclideanSpace ℂ A) := fun i => (M i).toEuclideanLin
  have ht : ∀ i, (T i).IsSymmetric := fun i => Matrix.isSymmetric_toEuclideanLin_iff.mpr (hm i)
  have hh : ∀ i k, Commute (T i) (T k) := by
    intro i k
    apply LinearMap.ext
    intro x
    change T i (T k x) = T k (T i x)
    apply WithLp.ofLp_injective
    simp only [T,Matrix.toLpLin_apply,Matrix.mulVec_mulVec,hc i k]
  let V := fun χ : I → ℂ => ⨅ i, Module.End.eigenspace (T i) (χ i)
  have he : iSup V = ⊤ := LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht
    (fun i k _ => hh i k)
  have hf : IsCompactElement (⊤ : Submodule ℂ (EuclideanSpace ℂ A)) :=
    (Submodule.fg_iff_compact _).mp Module.Finite.fg_top
  obtain ⟨S,hS⟩ := hf.exists_finset_of_le_iSup V he.ge
  have ho := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht).comp
    (show Function.Injective (fun i : S => (i : I → ℂ)) from Subtype.val_injective)
  have hs : DirectSum.IsInternal (fun i : S => V i) := by
    apply ho.isInternal_iff.mpr
    apply Submodule.orthogonal_eq_bot_iff.mpr
    apply top_unique
    rw [iSup_subtype]
    exact hS
  have hd : Module.finrank ℂ (EuclideanSpace ℂ A) = Fintype.card A := finrank_euclideanSpace
  let e : Fin (Fintype.card A) ≃ A := (Fintype.equivFin A).symm
  refine ⟨(hs.subordinateOrthonormalBasis hd ho).reindex e,
    fun i j => (hs.subordinateOrthonormalBasisIndex hd (e.symm j) ho).val i,?_⟩
  intro i j
  rw [OrthonormalBasis.reindex_apply]
  have he := hs.subordinateOrthonormalBasis_subordinate hd (e.symm j) ho
  have hg := Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp he i)
  exact congrArg (fun x : EuclideanSpace ℂ A => ⇑x) hg

theorem joint_frame (M : I → CMatrix A) (hm : ∀ i, (M i).IsHermitian)
    (hc : ∀ i k, M i * M k = M k * M i) :
    ∃ U : BasisU A, ∃ d : I → A → ℂ, ∀ i, inFrame U (M i) = Matrix.diagonal (d i) := by
  obtain ⟨b,d,hb⟩ := joint_vectors M hm hc
  let U : BasisU A := ⟨(EuclideanSpace.basisFun A ℂ).toBasis.toMatrix b.toBasis,
    (EuclideanSpace.basisFun A ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩
  refine ⟨U,d,fun i => ?_⟩
  have he : M i * (U : CMatrix A) = (U : CMatrix A) * Matrix.diagonal (d i) := by
    ext k j
    rw [Matrix.mul_diagonal,mul_comm]
    exact congrFun (hb i j) k
  rw [inFrame,Matrix.mul_assoc,he,← Matrix.mul_assoc,U.2.1,one_mul]

end StrongAdditivity
