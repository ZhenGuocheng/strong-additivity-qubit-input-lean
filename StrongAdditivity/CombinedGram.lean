import StrongAdditivity.LogDirection
import StrongAdditivity.OptimalPhaseBound
import StrongAdditivity.LabelAction

/-! # Relative Gram estimates from the lower coefficient bound -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Kronecker

variable {I B E A F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Fintype F] [DecidableEq F]

variable {K : I → Matrix B E ℂ} {a r : ℝ} {Y Z : I → Matrix A F ℂ}

omit [DecidableEq I] [DecidableEq B] [DecidableEq E] [DecidableEq A] [DecidableEq F] in
theorem GramLowerBound.transfer (hl : GramLowerBound K a) (ha : 0 < a)
    (hr : 0 ≤ r) (h : ∀ i, Z i * (Z i)ᴴ ≤ r • (Y i * (Y i)ᴴ)) :
    combine K Z * (combine K Z)ᴴ ≤
      ((Fintype.card I : ℝ)^2 * (r/a)) • (combine K Y * (combine K Y)ᴴ) := by
  have hh (i : I) : (K i ⊗ₖ Z i) * (K i ⊗ₖ Z i)ᴴ ≤
      (r/a) • (combine K Y * (combine K Y)ᴴ) := by
    rw [conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
    apply (tensor_mono_left (posSemidef_self_mul_conjTranspose _).nonneg (h i)).trans
    apply le_trans _ (smul_le_smul_of_nonneg_left (hl Y i) (div_nonneg hr ha.le))
    rw [Matrix.kronecker_smul,Matrix.kronecker_smul,smul_smul,div_mul_cancel₀ _ ha.ne']
  apply (gram_of_sum fun i => K i ⊗ₖ Z i).trans
  have hh' := Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i
  rw [Finset.sum_const,Finset.card_univ,← Nat.cast_smul_eq_nsmul ℝ] at hh'
  rw [sq, mul_smul,mul_smul]
  exact smul_le_smul_of_nonneg_left hh' (by positivity)

omit [Fintype I] [DecidableEq I] [DecidableEq F] in
theorem act_right_gram (N : I → CMatrix A) (Y : I → Matrix A F ℂ) (i : I)
    (h : (N i)ᴴ * N i ≤ r • (1 : CMatrix A)) :
    (act N Y i)ᴴ * act N Y i ≤ r • ((Y i)ᴴ * Y i) := by
  simpa only [act,Matrix.conjTranspose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.mul_assoc] using conj_mono h (Y i)

variable {N : I → CMatrix A} {M : B → CMatrix A}

omit [DecidableEq I] [DecidableEq E] [DecidableEq F] in
theorem Respects.right_gram (h : Respects K N M) (Y : I → Matrix A F ℂ)
    (hm : ∀ i, (M i)ᴴ * M i ≤ r • (1 : CMatrix A)) :
    (combine K (act N Y))ᴴ * combine K (act N Y) ≤ r • ((combine K Y)ᴴ * combine K Y) := by
  rw [h.combine_act]
  simpa only [Matrix.conjTranspose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,
    Matrix.mul_assoc] using conj_mono (labelOp_bound hm) (combine K Y)

end StrongAdditivity
