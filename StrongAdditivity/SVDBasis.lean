import StrongAdditivity.Polar
import StrongAdditivity.Rectangular

/-! # A singular value decomposition supported on the positive spectrum -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

structure SVDBasis (V : Matrix D F ℂ) where
  A : Type
  [finite : Fintype A]
  [decideEq : DecidableEq A]
  L : ReferenceIsometry A D
  R : ReferenceIsometry A F
  d : A → ℝ
  pos : ∀ i, 0 < d i
  eqn : V = L.matrix * realDiag d * R.matrixᴴ

attribute [instance] SVDBasis.finite SVDBasis.decideEq

theorem compact_spectrum {X : CMatrix D} (h : X.PosSemidef) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A)
      (L : ReferenceIsometry A D) (d : A → ℝ),
      Fintype.card A = X.rank ∧ (∀ i, 0 < d i) ∧ X = (L.matrix * realDiag d) * (L.matrix * realDiag d)ᴴ := by
  classical
  let U := h.isHermitian.eigenvectorUnitary
  let x := h.isHermitian.eigenvalues
  let A := {i // x i ≠ 0}
  let L := selectColumns U (Function.Embedding.subtype fun i => x i ≠ 0)
  let d := fun i : A => √(x i.val)
  have h₁ (i) : 0 ≤ x i := h.eigenvalues_nonneg i
  refine ⟨A,inferInstance,inferInstance,L,d,h.isHermitian.rank_eq_card_non_zero_eigs.symm,
    fun i => Real.sqrt_pos.mpr ((h₁ _).lt_of_ne i.property.symm),?_⟩
  have hh : X = outFrame U (realDiag x) := by
    rw [show realDiag x = inFrame U X from (hermitian_frame h.isHermitian).symm,out_in_frame]
  have he : realDiag d * realDiag d = realDiag (fun i : A => x i.val) := by
    rw [realDiag_mul]
    simp only [d,Real.mul_self_sqrt (h₁ _)]
  rw [Matrix.conjTranspose_mul,realDiag_adjoint,← Matrix.mul_assoc, Matrix.mul_assoc L.matrix,
    he,hh,outFrame,Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  simp only [realDiag,Matrix.mul_diagonal,Matrix.conjTranspose_apply,selectColumns,L,
    Matrix.submatrix_apply,Function.Embedding.subtype_apply,id_eq]
  let f := fun k => (U : CMatrix D) i k * (x k : ℂ) * star ((U : CMatrix D) j k)
  have hb : (∑ k : {k // ¬x k ≠ 0}, f k.val) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [f,not_not.mp k.property]
  have ht := Fintype.sum_subtype_add_sum_subtype (fun k => x k ≠ 0) f
  rw [hb, add_zero] at ht
  exact ht.symm

theorem svd_exists (V : Matrix D F ℂ) : Nonempty (SVDBasis V) := by
  obtain ⟨A,_,_,L,d,hc,hd,he⟩ := compact_spectrum (posSemidef_self_mul_conjTranspose V)
  have hr := hc.trans_le ((Matrix.rank_mul_le_left _ _).trans V.rank_le_card_width)
  obtain ⟨W,hw⟩ := ReferenceIsometry.exists_eq_mul_transpose_of_mul_conjTranspose_eq
    (L.matrix * realDiag d) V he.symm hr
  have hW : (W.matrixᵀ) * (W.matrixᵀ)ᴴ = 1 := by
    change W.matrixᵀ * W.matrixᴴᵀ = 1
    rw [← Matrix.transpose_mul,W.isometry,Matrix.transpose_one]
  let R : ReferenceIsometry A F := ⟨(W.matrixᵀ)ᴴ,by rw [Matrix.conjTranspose_conjTranspose,hW]⟩
  refine ⟨⟨A,L,R,d,hd,?_⟩⟩
  change V = _ * (W.matrixᵀ)ᴴᴴ
  rwa [Matrix.conjTranspose_conjTranspose]

end StrongAdditivity
