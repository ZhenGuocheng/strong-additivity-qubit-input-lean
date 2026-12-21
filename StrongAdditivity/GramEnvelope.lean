import StrongAdditivity.GramSandwich

/-! # A common majorant for nearby Gram matrices -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [Fintype B]

theorem gram_cross_le (X Y : Matrix A B ℂ) :
    X * Yᴴ + Y * Xᴴ ≤ X * Xᴴ + Y * Yᴴ := by
  have h := (Matrix.posSemidef_self_mul_conjTranspose (X - Y)).nonneg
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub] at h
  rw [← sub_nonneg]
  convert h using 1
  abel

theorem gram_sum_le (X Y : Matrix A B ℂ) :
    (X + Y) * (X + Y)ᴴ ≤ (2 : ℝ) • (X * Xᴴ + Y * Yᴴ) := by
  rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, two_smul]
  apply le_trans _ (add_le_add le_rfl (gram_cross_le X Y))
  exact le_of_eq (by abel)

theorem gram_close {X Z : Matrix A B ℂ} {P : CMatrix A}
    (hp : X * Xᴴ ≤ P) (hz : Z * Zᴴ ≤ P) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let Y := X + t • Z
    Y * Yᴴ ≤ X * Xᴴ + (3 * t) • P ∧ X * Xᴴ ≤ Y * Yᴴ + (2 * t) • P := by
  have hs : 0 ≤ Z * Zᴴ := (posSemidef_self_mul_conjTranspose _).nonneg
  have hb : X * Zᴴ + Z * Xᴴ ≤ (2 : ℝ) • P := by
    rw [two_smul]
    exact (gram_cross_le X Z).trans (add_le_add hp hz)
  have ha : -(X * Zᴴ + Z * Xᴴ) ≤ (2 : ℝ) • P := by
    rw [two_smul]
    simpa only [Matrix.conjTranspose_neg, Matrix.mul_neg, Matrix.neg_mul, ← neg_add] using (gram_cross_le X (-Z)).trans
      (add_le_add hp (show (-Z) * (-Z)ᴴ ≤ P from by simpa using hz))
  have he : (X + t • Z) * (X + t • Z)ᴴ =
      X * Xᴴ + t • (X * Zᴴ + Z * Xᴴ) + (t*t) • (Z * Zᴴ) := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_add]
    abel
  dsimp only
  rw [he]
  constructor
  · have h₁ := smul_le_smul_of_nonneg_left hb ht
    have h₂ := (smul_le_smul_of_nonneg_left hz (mul_nonneg ht ht)).trans
      (smul_le_smul_of_nonneg_right (mul_le_of_le_one_right ht ht') (hs.trans hz))
    rw [add_assoc]
    apply add_le_add le_rfl
    convert add_le_add h₁ h₂ using 1
    rw [smul_smul, ← add_smul, show t*2+t = 3*t by ring]
  · have h₁ := smul_le_smul_of_nonneg_left ha ht
    rw [smul_neg, smul_smul, mul_comm t] at h₁
    have h₂ := smul_nonneg (mul_nonneg ht ht) hs
    rw [add_assoc, add_assoc, le_add_iff_nonneg_right]
    convert add_nonneg (neg_le_iff_add_nonneg.mp h₁) h₂ using 1
    abel

end StrongAdditivity
