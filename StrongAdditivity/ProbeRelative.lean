import StrongAdditivity.LogTaylor

/-! # Bounding the normalized linear and quadratic Gram coefficients -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y H D Q : CMatrix A} {c r t : ℝ}

def cross (X Y : CMatrix A) := X * Yᴴ + Y * Xᴴ

omit [DecidableEq A] in
theorem cross_order (X Y : CMatrix A) :
    -(X*Xᴴ+Y*Yᴴ) ≤ cross X Y ∧ cross X Y ≤ X*Xᴴ+Y*Yᴴ := by
  have ha := (posSemidef_self_mul_conjTranspose (X+Y)).nonneg
  have hb := (posSemidef_self_mul_conjTranspose (X-Y)).nonneg
  simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_sub,Matrix.add_mul,Matrix.sub_mul,
    Matrix.mul_add,Matrix.mul_sub] at ha hb
  unfold cross
  constructor
  · apply sub_nonneg.mp
    convert ha using 1
    abel
  · apply sub_nonneg.mp
    convert hb using 1
    abel

omit [DecidableEq A] in
theorem cross_relative (h : Y * Yᴴ ≤ c • (X * Xᴴ)) (hc : 1 ≤ c) :
    RelativeOrder (X * Xᴴ) (cross X Y) (2*c) := by
  have hm : X * Xᴴ + Y * Yᴴ ≤ (2*c) • (X * Xᴴ) := by
    rw [two_mul,add_smul]
    exact add_le_add (le_smul_of_one_le_left (posSemidef_self_mul_conjTranspose X).nonneg hc) h
  obtain ⟨hl,hu⟩ := cross_order X Y
  have hp : 0 ≤ c := zero_le_one.trans hc
  exact ⟨by positivity,(neg_smul _ _).le.trans ((neg_le_neg hm).trans hl),hu.trans hm⟩

omit [DecidableEq A] in
theorem square_relative (h : Y * Yᴴ ≤ c • (X * Xᴴ)) (hc : 1 ≤ c) :
    RelativeOrder (X * Xᴴ) (Y * Yᴴ) (2*c) := by
  have hp : 0 ≤ c := zero_le_one.trans hc
  have hn := (posSemidef_self_mul_conjTranspose X).nonneg
  refine ⟨by positivity,?_,h.trans (smul_le_smul_of_nonneg_right (by linarith) hn)⟩
  rw [neg_smul]
  exact (neg_nonpos.mpr (smul_nonneg (by positivity) hn)).trans
    (posSemidef_self_mul_conjTranspose Y).nonneg

theorem right_cross (X Q : CMatrix A) (hq : ‖Q‖ ≤ 1) :
    RelativeOrder (X * Xᴴ) (X * (Q + Qᴴ) * Xᴴ) 2 := by
  have he : X * (Q + Qᴴ) * Xᴴ = cross X (X*Q) := by
    rw [cross,Matrix.conjTranspose_mul,Matrix.mul_add,Matrix.add_mul,add_comm,Matrix.mul_assoc X Qᴴ]
  have hu : Q * Qᴴ ≤ 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    have hh := CStarAlgebra.star_mul_le_algebraMap_norm_sq (star Q)
    rw [star_star,norm_star,Algebra.algebraMap_eq_smul_one] at hh
    exact hh.trans ((smul_le_smul_of_nonneg_right
      (show ‖Q‖^2 ≤ 1 by simpa using pow_le_pow_left₀ (norm_nonneg Q) hq 2)
      (zero_le_one : (0:CMatrix A) ≤ 1)).trans_eq (one_smul _ _))
  rw [he,show (2:ℝ) = 2*1 by norm_num]
  refine cross_relative ?_ le_rfl
  rw [Matrix.conjTranspose_mul,one_smul]
  simpa only [Matrix.mul_assoc,Matrix.one_mul] using conj_mono' hu X

end StrongAdditivity.IntegralProbe
