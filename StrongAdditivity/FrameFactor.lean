import StrongAdditivity.FrameColumns

/-! # Factorization of the flagged map with the singular values in the middle -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace CoefficientFrame
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [Fintype E]
    {A : I → Type} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] {a : ℝ}

omit [Fintype B] [Fintype E] in
theorem piece (L : ∀ i, Matrix B (A i) ℂ) (R : ∀ i, Matrix E (A i) ℂ)
    (Δ : ∀ i, CMatrix (A i)) (a : ℝ) (i : I) :
    (frame a L * slot A i) * Δ i * (frame a R * slot A i)ᴴ =
    flagProj a i ⊗ₖ (L i * Δ i * (R i)ᴴ) := by
  have hl : frame a L * slot A i = Matrix.of fun x y => flagVector a i x.1 * L i x.2 y := by
    ext x y
    exact entry a L i x y
  have hr : frame a R * slot A i = Matrix.of fun x y => flagVector a i x.1 * R i x.2 y := by
    ext x y
    exact entry a R i x y
  rw [hl,hr]
  ext x y
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,star_mul,
    Matrix.kroneckerMap_apply,flagProj,rankOneMatrix_apply,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_congr rfl fun k _ => by ring

def fill (A : I → Type) [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (Δ : ∀ i, CMatrix (A i)) (i : I) :=
  slot A i * Δ i * (slot A i)ᴴ

def middle (Δ : ∀ i, CMatrix (A i)) (Y : I → Matrix D F ℂ) :=
  combine (fill A Δ) Y

def half (P : Matrix B (Σ i, A i) ℂ) (Δ : ∀ i, CMatrix (A i)) (Y : I → Matrix D F ℂ) :=
  combine (fun i => P * fill A Δ i) Y

omit [Fintype B] in
theorem half_eq [Fintype D] [DecidableEq D] (P : Matrix B (Σ i, A i) ℂ)
    (Δ : ∀ i, CMatrix (A i)) (Y : I → Matrix D F ℂ) :
    half P Δ Y = (P ⊗ₖ (1:CMatrix D)) * middle Δ Y := by
  simp only [half,middle,combine_tensor,Matrix.mul_sum,← Matrix.mul_kronecker_mul,Matrix.one_mul]

omit [Fintype B] [Fintype E] in
theorem half_right [Fintype F] [DecidableEq F] (P : Matrix B (Σ i, A i) ℂ)
    (Q : Matrix E (Σ i, A i) ℂ) (Δ : ∀ i, CMatrix (A i)) (Y : I → Matrix D F ℂ) :
    half P Δ Y * (Q ⊗ₖ (1:CMatrix F))ᴴ =
    combine (fun i => P * slot A i * Δ i * (Q * slot A i)ᴴ) Y := by
  simp only [half,fill,combine_tensor,Matrix.sum_mul,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.mul_one,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

omit [Fintype B] [Fintype E] in
theorem half_flag [Fintype F] [DecidableEq F]
    (L : ∀ i, Matrix B (A i) ℂ) (R : ∀ i, Matrix E (A i) ℂ)
    (Δ : ∀ i, CMatrix (A i)) (K : I → Matrix B E ℂ)
    (hk : ∀ i, K i = L i * Δ i * (R i)ᴴ) (a : ℝ) (Y : I → Matrix D F ℂ) :
    combine (flagged a K) Y = half (frame a L) Δ Y * (frame a R ⊗ₖ (1:CMatrix F))ᴴ := by
  rw [half_right]
  congr 1
  funext i
  rw [piece,flagged,hk]

omit [Fintype B] [Fintype E] in
theorem factor [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    (L : ∀ i, Matrix B (A i) ℂ) (R : ∀ i, Matrix E (A i) ℂ)
    (Δ : ∀ i, CMatrix (A i)) (K : I → Matrix B E ℂ)
    (hk : ∀ i, K i = L i * Δ i * (R i)ᴴ) (a : ℝ) (Y : I → Matrix D F ℂ) :
    combine (flagged a K) Y = (frame a L ⊗ₖ (1:CMatrix D)) * middle Δ Y *
      (frame a R ⊗ₖ (1:CMatrix F))ᴴ := by
  rw [half_flag L R Δ K hk,half_eq]

end CoefficientFrame

end StrongAdditivity
