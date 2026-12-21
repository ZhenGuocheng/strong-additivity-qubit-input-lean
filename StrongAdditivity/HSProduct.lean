import StrongAdditivity.HilbertSchmidt
import StrongAdditivity.GramSandwich

/-! # Operator bounds acting on Hilbert–Schmidt matrices -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] [Fintype C]

omit [DecidableEq B] in
theorem HS_mul_of_le {L : Matrix C A ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hl : Lᴴ * L ≤ r^2 • (1 : CMatrix A)) (M : Matrix A B ℂ) :
    HS (L * M) ≤ r * HS M := by
  apply le_of_sq_le_sq _ (mul_nonneg hr (HS_nonneg _))
  rw [HS_sq, hsSq, mul_pow, HS_sq, hsSq]
  classical
  have he := trace_mono_re (conj_mono hl M)
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul, Complex.smul_re,
    smul_eq_mul, Matrix.trace_mul_comm Mᴴ M] at he
  rw [Matrix.trace_mul_comm, Matrix.conjTranspose_mul, Matrix.mul_assoc Mᴴ, ← Matrix.mul_assoc Lᴴ]
  simpa only [Matrix.mul_assoc] using he

omit [DecidableEq B] in
theorem HS_mul_left (L : CMatrix A) (M : Matrix A B ℂ) :
    HS (L * M) ≤ ‖L‖ * HS M := by
  refine HS_mul_of_le (norm_nonneg L) ?_ M
  simpa only [Matrix.star_eq_conjTranspose, Algebra.algebraMap_eq_smul_one] using
    CStarAlgebra.star_mul_le_algebraMap_norm_sq L

omit [DecidableEq A] in
theorem HS_mul_right (M : Matrix A B ℂ) (L : CMatrix B) :
    HS (M * L) ≤ ‖L‖ * HS M := by
  rw [← HS_adj, Matrix.conjTranspose_mul]
  have h := HS_mul_left Lᴴ Mᴴ
  rw [HS_adj, show ‖Lᴴ‖ = ‖L‖ from norm_star L] at h
  exact h

theorem order_square {R : CMatrix A} {r : ℝ} (hh : R.IsHermitian)
    (hl : -(r • (1 : CMatrix A)) ≤ R) (hu : R ≤ r • (1 : CMatrix A)) :
    Rᴴ * R ≤ r^2 • (1 : CMatrix A) := by
  have hc : Commute (r • (1 : CMatrix A) - R) (r • (1 : CMatrix A) + R) := by
    change _ * _ = _ * _
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_sub,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_add, smul_sub]
    abel
  have h := Commute.mul_nonneg (sub_nonneg.mpr hu) (by rw [add_comm]; exact neg_le_iff_add_nonneg.mp hl) hc
  rw [Matrix.sub_mul, Matrix.mul_add, Matrix.mul_add] at h
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one, smul_smul] at h
  rw [hh.eq, sq, ← sub_nonneg]
  convert h using 1
  abel

end StrongAdditivity
