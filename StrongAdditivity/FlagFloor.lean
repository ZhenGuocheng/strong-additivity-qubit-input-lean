import StrongAdditivity.FrameFactor
import StrongAdditivity.FlagFrameOrder

/-! # Individual Gram bounds from the compact coefficient factorization -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace CoefficientFrame
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {a : ℝ}

theorem cut (Δ : ∀ i, CMatrix (A i)) (i : I) :
    fill A Δ i * slot A i = slot A i * Δ i := by
  rw [fill,Matrix.mul_assoc,slot_isometry,Matrix.mul_one]

theorem cut_other (Δ : ∀ i, CMatrix (A i)) {i j : I} (h : i ≠ j) :
    fill A Δ i * slot A j = 0 := by
  rw [fill,Matrix.mul_assoc,slot_disjoint h,Matrix.mul_zero]

omit [Fintype B] in
theorem half_part [Fintype F] [DecidableEq F] (P : Matrix B (Σ i, A i) ℂ)
    (Δ : ∀ i, CMatrix (A i)) (Y : I → Matrix D F ℂ) (i : I) :
    half P Δ Y * (slot A i ⊗ₖ (1:CMatrix F)) = (P * slot A i * Δ i) ⊗ₖ Y i := by
  rw [half,combine_tensor,Matrix.sum_mul,Finset.sum_eq_single i]
  · rw [← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.mul_assoc,cut,← Matrix.mul_assoc]
  · intro j _ h
    rw [← Matrix.mul_kronecker_mul,Matrix.mul_assoc,cut_other Δ h,Matrix.mul_zero,
      Matrix.zero_kronecker]
  · simp

omit [Fintype B] in
theorem frame_lower [Fintype F] [DecidableEq F] (P : Matrix B (Σ i, A i) ℂ) (Q : Matrix E (Σ i, A i) ℂ)
    (Δ : ∀ i, CMatrix (A i)) (Y : I → Matrix D F ℂ) (i : I)
    (ha : 0 ≤ a) (hq : a • (1:CMatrix (Σ i, A i)) ≤ Qᴴ * Q) :
    let M := P * slot A i * Δ i
    let V := half P Δ Y * (Q ⊗ₖ (1:CMatrix F))ᴴ
    (M * Mᴴ) ⊗ₖ (a • (Y i * (Y i)ᴴ)) ≤ V * Vᴴ := by
  classical
  have hj : (slot A i ⊗ₖ (1:CMatrix F))ᴴ * (slot A i ⊗ₖ (1:CMatrix F)) = 1 := by
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      slot_isometry,Matrix.one_mul,Matrix.one_kronecker_one]
  have hg {J : Type} [Fintype J] (T : Matrix (B × D) J ℂ) :
      (√a • T) * (√a • T)ᴴ = a • (T * Tᴴ) := by
    rw [Matrix.conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,Real.mul_self_sqrt ha]
  have hr := restriction (√a • half P Δ Y) _ hj
  rw [Matrix.smul_mul,hg,hg,half_part,Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul] at hr
  dsimp only
  rw [Matrix.kronecker_smul]
  exact hr.trans (gram_floor _ Q hq)

theorem column_iso (R : ∀ i, Matrix E (A i) ℂ) (hr : ∀ i, (R i)ᴴ * R i = 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (i : I) :
    (frame a R * slot A i)ᴴ * (frame a R * slot A i) = 1 := by
  have he : plain R * slot A i = R i := by
    ext x y
    rw [select]
    rfl
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc (slot A i)ᴴ,
    gram R hr ha ha',Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,slot_isometry,Matrix.mul_smul,Matrix.smul_mul]
  rw [← Matrix.mul_assoc _ (plain R)ᴴ,Matrix.mul_assoc _ (plain R),he,
    ← Matrix.conjTranspose_mul,he,hr,← add_smul,add_sub_cancel,one_smul]

theorem flagged_lower (K : I → Matrix B E ℂ) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    GramLowerBound (flagged a K) a := by
  classical
  let s := fun i => Classical.choice (svd_exists (K i))
  let L := fun i => (s i).L.matrix
  let R := fun i => (s i).R.matrix
  let Δ := fun i => realDiag (s i).d
  have hr : ∀ i, (R i)ᴴ * R i = 1 := fun i => (s i).R.isometry
  have hk : ∀ i, K i = L i * Δ i * (R i)ᴴ := fun i => (s i).eqn
  intro D F _ Y i
  have hi : flagged a K i = (frame a L * slot (fun j => (s j).A) i) * Δ i * (frame a R * slot (fun j => (s j).A) i)ᴴ := by
    rw [piece,flagged]
    exact congrArg (fun U => flagProj a i ⊗ₖ U) (hk i)
  have he {X Y Z : Type} [Fintype Y] [Fintype Z] [DecidableEq Y]
      (T : Matrix X Y ℂ) (U : Matrix Z Y ℂ) (hu : Uᴴ * U = 1) :
      T * Uᴴ * (T * Uᴴ)ᴴ = T * Tᴴ := by
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,← Matrix.mul_assoc,
      Matrix.mul_assoc T,hu,Matrix.mul_one]
  rw [half_flag L R Δ K hk,hi,he _ _ (column_iso R hr ha ha' i)]
  exact frame_lower _ _ Δ Y i ha (lower R hr ha ha')

end CoefficientFrame

end StrongAdditivity
