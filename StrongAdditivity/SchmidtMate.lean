import StrongAdditivity.UniformFrame
import StrongAdditivity.QutritFrames

/-! # Equal Schmidt coefficients and the antiunitary between the two supports -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I A B : Type} [Fintype I] [DecidableEq I] [Nonempty I]
  [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem coherent_coeff (V : ReferenceIsometry I A) (W : ReferenceIsometry I B) :
    coeff (V.applyPureVector (coherent W)).amp =
      invRoot (Fintype.card I) • (V.matrix * W.matrixᵀ) := by
  ext a b
  change (V.matrix *ᵥ fun i => (coherent W).amp (i,b)) a = _
  simp only [Matrix.mulVec,dotProduct,coherent_amp,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.transpose_apply,invRoot,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The scaled partial inner product with v in the second register. -/
def schmidtMate (V : ReferenceIsometry I A) (W : ReferenceIsometry I B) (v : B → ℂ) :=
  (Real.sqrt (Fintype.card I : ℝ) : ℂ) •
    (coeff (V.applyPureVector (coherent W)).amp *ᵥ star v)

theorem schmidtMate_coord (V : ReferenceIsometry I A) (W : ReferenceIsometry I B)
    (z : I → ℂ) : schmidtMate V W (W.matrix *ᵥ z) = V.matrix *ᵥ star z := by
  have hn : (Real.sqrt (Fintype.card I : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  rw [schmidtMate,coherent_coeff,Matrix.smul_mulVec,smul_smul,invRoot,mul_inv_cancel₀ hn,
    one_smul,← Matrix.mulVec_mulVec,Matrix.mulVec_transpose,Matrix.star_mulVec,
    Matrix.vecMul_vecMul,W.isometry,Matrix.vecMul_one]

theorem schmidtMate_conjugate (V : ReferenceIsometry I A) (W : ReferenceIsometry I B)
    (x y : B → ℂ) (c : ℂ) :
    schmidtMate V W (c • x + y) = star c • schmidtMate V W x + schmidtMate V W y := by
  simp only [schmidtMate,star_add,star_smul,Matrix.mulVec_add,Matrix.mulVec_smul,smul_add]
  rw [smul_comm]

omit [Nonempty I] in
theorem frame_inner (V : ReferenceIsometry I A) (x y : I → ℂ) :
    star (V.matrix *ᵥ x) ⬝ᵥ (V.matrix *ᵥ y) = star x ⬝ᵥ y := by
  rw [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul,V.isometry,Matrix.vecMul_one]

theorem schmidtMate_inner (V : ReferenceIsometry I A) (W : ReferenceIsometry I B)
    {x y : B → ℂ} (hx : x ∈ supp (frameState W)) (hy : y ∈ supp (frameState W)) :
    star (schmidtMate V W x) ⬝ᵥ schmidtMate V W y = star (star x ⬝ᵥ y) := by
  rw [frame_support,mem_imageSpace] at hx hy
  obtain ⟨u,_,rfl⟩ := hx
  obtain ⟨v,_,rfl⟩ := hy
  rw [schmidtMate_coord,schmidtMate_coord,frame_inner,frame_inner,star_star,
    dotProduct_comm,star_dotProduct v u]

theorem schmidtMate_inverse (V : ReferenceIsometry I A) (W : ReferenceIsometry I B)
    {x : B → ℂ} (hx : x ∈ supp (frameState W)) :
    schmidtMate V W x ∈ supp (frameState V) ∧ schmidtMate W V (schmidtMate V W x) = x := by
  rw [frame_support,mem_imageSpace] at hx
  obtain ⟨u,_,rfl⟩ := hx
  rw [schmidtMate_coord,schmidtMate_coord,star_star,frame_support,mem_imageSpace]
  exact ⟨⟨star u,Submodule.mem_top,rfl⟩,rfl⟩

end StrongAdditivity
