import StrongAdditivity.BinProjection
import StrongAdditivity.LinkInverse
import StrongAdditivity.LabelLifts

/-! # Matching spectral bins is contractive in operator norm -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A]

theorem binMask_gram (a b : A → ℤ) (X : CMatrix A) :
    (binMask a b X)ᴴ * binMask a b X =
      ∑ k ∈ Finset.univ.image b, binProj b k * (Xᴴ * binProj a k * X) * binProj b k := by
  rw [binMask_sum,Matrix.conjTranspose_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Matrix.mul_sum,Finset.sum_eq_single_of_mem k hk]
  · simp only [Matrix.conjTranspose_mul,binProj_adj,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (binProj a k) (binProj a k),binProj_idem]
  · intro l _ hl
    simp only [Matrix.conjTranspose_mul,binProj_adj,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (binProj a k) (binProj a l),binProj_orth a hl.symm]
    simp

theorem binMask_norm (a b : A → ℤ) (X : CMatrix A) :
    ‖binMask a b X‖ ≤ ‖X‖ := by
  have he : (binMask a b X)ᴴ * binMask a b X ≤ ‖X‖^2 • (1 : CMatrix A) := by
    rw [binMask_gram]
    calc
      _ ≤ ∑ k ∈ Finset.univ.image b, ‖X‖^2 • binProj b k := by
        refine Finset.sum_le_sum fun k _ => ?_
        have hl := conj_mono (binProj_le a k) X
        rw [Matrix.mul_one] at hl
        have hh := conj_mono (hl.trans (op_square (le_refl ‖X‖))) (binProj b k)
        rwa [binProj_adj,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,binProj_idem] at hh
      _ = _ := by rw [← Finset.smul_sum,binProj_sum]
  exact (gram_norm_le (sq_nonneg _) he).trans_eq (Real.sqrt_sq (norm_nonneg _))

theorem realDiag_norm {x : A → ℝ} {c : ℝ} (hc : 0 ≤ c) (hx : ∀ i, |x i| ≤ c) :
    ‖realDiag x‖ ≤ c := by
  have he : (realDiag x)ᴴ * realDiag x ≤ c^2 • (1 : CMatrix A) := by
    rw [realDiag_adjoint,realDiag_mul,← realDiag_one A,realDiag_smul]
    apply realDiag_mono
    intro i
    simpa only [one_mul,mul_one,← sq,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
  exact (gram_norm_le (sq_nonneg _) he).trans_eq (Real.sqrt_sq hc)

end StrongAdditivity
