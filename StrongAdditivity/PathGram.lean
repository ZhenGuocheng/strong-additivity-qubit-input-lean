import StrongAdditivity.RootConnector
import StrongAdditivity.LinkInverse

/-! # Order inequalities from the two relative path norms -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open IntegralProbe Frequency
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X P Q : CMatrix A} {s t : ℝ}
variable {Y : CMatrix A}

theorem scaled_norm_gram (P : CMatrix A) (h : ‖P‖ ≤ s) :
    P * Pᴴ ≤ s^2 • (1 : CMatrix A) := by
  apply (gram_interchange P (sq_nonneg _)).mpr
  have he : Pᴴ * P ≤ ‖P‖^2 • (1 : CMatrix A) := by
    simpa only [Matrix.star_eq_conjTranspose,Algebra.algebraMap_eq_smul_one] using
      CStarAlgebra.star_mul_le_algebraMap_norm_sq P
  exact he.trans (smul_le_smul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h 2)
    (by exact zero_le_one))

theorem relative_gram (hx : IsUnit X) (h : ‖relativeLink X Y P‖ ≤ s) :
    P * (Y*Yᴴ) * Pᴴ ≤ s^2 • (X*Xᴴ) := by
  have hh := conj_mono' (scaled_norm_gram _ h) (leftRoot X)
  rw [Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,
    ← Matrix.mul_assoc (leftRoot X),relative_link hx,
    Matrix.mul_assoc (P * leftRoot Y),← Matrix.conjTranspose_mul,relative_link hx,
    Matrix.conjTranspose_mul,(leftRoot_herm _).eq,(leftRoot_herm _).eq,
    leftRoot_sq,← Matrix.mul_assoc,Matrix.mul_assoc P,leftRoot_sq] at hh
  exact hh

end StrongAdditivity
