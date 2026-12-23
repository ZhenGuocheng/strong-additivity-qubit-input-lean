import StrongAdditivity.HermitianLipschitz
import StrongAdditivity.HermitianDilation

/-! # Lipschitz control of singular-value phases by Hermitian dilation -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

theorem upper_corner (M : Matrix A B ℂ) (t : ℝ) :
    (singular t (dilate M)).submatrix Sum.inl Sum.inr = singular t M := by
  have he := phase_intertwines (posSemidef_conjTranspose_mul_self (dilate M)).isHermitian
    (posSemidef_conjTranspose_mul_self M).isHermitian
    (show (dilate M)ᴴ * dilate M * inclusion A B = inclusion A B * (Mᴴ*M) by
      rw [(dilate_herm M).eq,dilate_inclusion]) t
  ext i j
  rw [Matrix.submatrix_apply,← column_inclusion (singular t (dilate M)) (Sum.inl i) j,
    singular,Matrix.mul_assoc,he,
    ← Matrix.mul_assoc,singular]
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  simp only [column_inclusion,dilate,fromBlocks_apply₁₂]

theorem singular_lipschitz (M N : Matrix A B ℂ) (t : ℝ) :
    HS (singular t M - singular t N) ≤ √(2*(1+4*t^2)) * HS (M-N) := by
  have he := corner_norm (singular t (dilate M) - singular t (dilate N))
  change HS ((singular t (dilate M)).submatrix Sum.inl Sum.inr -
    (singular t (dilate N)).submatrix Sum.inl Sum.inr) ≤ _ at he
  rw [upper_corner,upper_corner] at he
  refine he.trans ?_
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (HS_nonneg _))
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  have hh := hermitian_lipschitz (dilate_herm M) (dilate_herm N) t
  rw [dilate_sub,dilate_mass] at hh
  exact hh.trans_eq (by ring)

theorem singular_bound (M N : Matrix A B ℂ) (ht : |t| ≤ 1) :
    HS (singular t M - singular t N) ≤ 4 * HS (M-N) := by
  refine (singular_lipschitz M N t).trans (mul_le_mul_of_nonneg_right ?_ (HS_nonneg _))
  apply Real.sqrt_le_iff.mpr
  obtain ⟨h₁,h₂⟩ := abs_le.mp ht
  constructor <;> nlinarith

end StrongAdditivity.Imaginary
