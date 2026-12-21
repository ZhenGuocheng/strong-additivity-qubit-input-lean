import StrongAdditivity.BlockForm
import StrongAdditivity.HSProduct

/-! # Block diagonal actions on the coefficient labels -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I B E A F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Fintype F] [DecidableEq F]

def labelOp (N : B → CMatrix A) : CMatrix (B × A) :=
  Matrix.of fun x y => if x.1 = y.1 then N x.1 x.2 y.2 else 0

omit [Fintype B] [Fintype A] [DecidableEq A] in
theorem labelOp_adj (N : B → CMatrix A) :
    (labelOp N)ᴴ = labelOp (fun i => (N i)ᴴ) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j
  · subst j; simp [labelOp]
  · simp [labelOp,h,Ne.symm h]

omit [Fintype F] [DecidableEq F] [DecidableEq A] in
theorem labelOp_apply (N : B → CMatrix A) (Y : Matrix (B × A) F ℂ) (i : B) (x : A) (y : F) :
    (labelOp N * Y) (i,x) y = ∑ z, N i x z * Y (i,z) y := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,labelOp,ite_mul]

omit [DecidableEq A] in
theorem labelOp_mul (N M : B → CMatrix A) :
    labelOp N * labelOp M = labelOp (fun i => N i * M i) := by
  ext ⟨i,x⟩ ⟨j,y⟩
  rw [labelOp_apply]
  by_cases h : i = j <;> simp [h,labelOp,Matrix.mul_apply]

theorem labelOp_mono {N M : B → CMatrix A} (h : ∀ i, N i ≤ M i) :
    labelOp N ≤ labelOp M := by
  let X := fun i => CFC.sqrt (M i - N i)
  have he : (labelOp X)ᴴ * labelOp X = labelOp M - labelOp N := by
    rw [labelOp_adj,labelOp_mul]
    have hu (i : B) : (X i)ᴴ * X i = M i - N i := by
      have hh := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (M i - N i))).isHermitian
      rw [show (X i)ᴴ = X i from hh.eq]
      exact CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr (h i))
    simp_rw [hu]
    ext ⟨i,x⟩ ⟨j,y⟩
    by_cases h : i = j <;> simp [h,labelOp]
  rw [← sub_nonneg,← he]
  exact (posSemidef_conjTranspose_mul_self _).nonneg

theorem labelOp_bound {N : B → CMatrix A} {r : ℝ} (h : ∀ i, (N i)ᴴ * N i ≤ r • (1 : CMatrix A)) :
    (labelOp N)ᴴ * labelOp N ≤ r • (1 : CMatrix (B × A)) := by
  rw [labelOp_adj,labelOp_mul]
  apply (labelOp_mono h).trans_eq
  ext ⟨i,x⟩ ⟨j,y⟩
  by_cases h : i = j <;> simp [h,labelOp,Matrix.one_apply]

end StrongAdditivity
