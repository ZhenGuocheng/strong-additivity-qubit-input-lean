import StrongAdditivity.LinkControl
import StrongAdditivity.BandSum

/-! # Polynomial bounds for the two changes of coordinates at a link -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A} {c : ℝ}

theorem gram_norm_le (hc : 0 ≤ c) (h : Xᴴ * X ≤ c • (1 : CMatrix A)) :
    ‖X‖ ≤ √c := by
  rw [← Algebra.algebraMap_eq_smul_one,
    ← CStarAlgebra.norm_le_iff_le_algebraMap _ hc (posSemidef_conjTranspose_mul_self X).nonneg,
    ← Matrix.star_eq_conjTranspose,CStarRing.norm_star_mul_self] at h
  exact Real.le_sqrt_of_sq_le (by simpa only [sq] using h)

theorem gram_unit (hx : (X * Xᴴ).PosDef) : IsUnit X := by
  exact isUnit_of_mul_isUnit_left hx.isUnit

theorem row_change_bound (hx : IsUnit X) (hc : 0 < c) (h : c • (Y * Yᴴ) ≤ X * Xᴴ) :
    ‖X⁻¹ * Y‖ ≤ √(c⁻¹) := by
  have he := Matrix.nonsing_inv_mul X ((Matrix.isUnit_iff_isUnit_det _).mp hx)
  have hu := conj_mono' (inv_dominate hc h) X⁻¹
  rw [Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc X⁻¹ X,he,Matrix.one_mul,
    ← Matrix.conjTranspose_mul,he,Matrix.conjTranspose_one] at hu
  apply gram_norm_le (inv_nonneg.mpr hc.le)
  apply (gram_interchange _ (inv_nonneg.mpr hc.le)).mp
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  simpa only [Matrix.mul_assoc] using hu

theorem col_change_bound (hx : IsUnit X) (hc : 0 < c) (h : c • (Yᴴ * Y) ≤ Xᴴ * X) :
    ‖Y * X⁻¹‖ ≤ √(c⁻¹) := by
  have he := Matrix.mul_nonsing_inv X ((Matrix.isUnit_iff_isUnit_det _).mp hx)
  have hu := conj_mono (inv_dominate hc h) X⁻¹
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc (X⁻¹)ᴴ (Xᴴ * X) X⁻¹,
    Matrix.mul_assoc Xᴴ X, he,Matrix.mul_one,← Matrix.conjTranspose_mul,he,
    Matrix.conjTranspose_one] at hu
  apply gram_norm_le (inv_nonneg.mpr hc.le)
  rw [Matrix.conjTranspose_mul]
  simpa only [Matrix.mul_assoc] using hu

end StrongAdditivity
