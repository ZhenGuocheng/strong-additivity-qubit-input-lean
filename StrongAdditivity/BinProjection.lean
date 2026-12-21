import StrongAdditivity.BandSum

/-! # Orthogonal partitions associated to integer spectral bins -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

def binProj (a : A → ℤ) (k : ℤ) :=
  realDiag (fun i => if a i = k then 1 else 0)

omit [Fintype A] in
@[simp] theorem binProj_adj (a : A → ℤ) (k : ℤ) :
    (binProj a k)ᴴ = binProj a k := realDiag_adjoint _

@[simp] theorem binProj_idem (a : A → ℤ) (k : ℤ) :
    binProj a k * binProj a k = binProj a k := by
  rw [binProj,realDiag_mul]
  congr 1
  funext i
  split <;> simp

theorem binProj_orth (a : A → ℤ) {k l : ℤ} (h : k ≠ l) :
    binProj a k * binProj a l = 0 := by
  rw [binProj,binProj,realDiag_mul]
  have he : (fun i => (if a i = k then (1:ℝ) else 0) * (if a i = l then 1 else 0)) =
      fun _ => 0 := by
    funext i
    by_cases he : a i = k
    · simp [he,h]
    · simp [he]
  rw [he]
  simp [realDiag]

omit [Fintype A] in
theorem binProj_le (a : A → ℤ) (k : ℤ) : binProj a k ≤ 1 := by
  rw [binProj,← realDiag_one A]
  apply realDiag_mono
  intro i
  split <;> simp

theorem binProj_sum (a : A → ℤ) :
    ∑ k ∈ Finset.univ.image a, binProj a k = 1 := by
  ext i j
  by_cases h : i = j
  · subst j
    rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem (a i)
      (Finset.mem_image_of_mem a (Finset.mem_univ i))]
    · simp [binProj,realDiag]
    · intro k _ hk
      simp [binProj,realDiag,Ne.symm hk]
  · simp [Matrix.sum_apply,binProj,realDiag,h]

def binMask (a b : A → ℤ) (X : CMatrix A) : CMatrix A :=
  Matrix.of fun i j => if a i = b j then X i j else 0

theorem binMask_sum (a b : A → ℤ) (X : CMatrix A) :
    binMask a b X = ∑ k ∈ Finset.univ.image b, binProj a k * X * binProj b k := by
  ext i j
  rw [Matrix.sum_apply,Finset.sum_eq_single_of_mem (b j)
    (Finset.mem_image_of_mem b (Finset.mem_univ j))]
  · by_cases h : a i = b j <;> simp [binMask,binProj,realDiag,h]
  · intro k _ hk
    simp [binProj,realDiag,Ne.symm hk]

end StrongAdditivity
