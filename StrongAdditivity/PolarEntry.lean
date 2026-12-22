import StrongAdditivity.LinkMultiplier

/-! # The column coefficient in the two spectral bases -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Set
open scoped Kronecker Matrix.Norms.L2Operator
variable {I A : Type} [Fintype A] [DecidableEq A]
    {Y N : I → CMatrix A} {i k : I} {r c L : ℝ}

theorem col_factor (x y : CMatrix A) :
    x*yᴴ = leftRoot x * linkV .col x y * leftRoot y := by
  have hx : x = leftRoot x * ((polar_form x).choose : CMatrix A) :=
    (polar_form x).choose_spec
  have hy : y = leftRoot y * ((polar_form y).choose : CMatrix A) :=
    (polar_form y).choose_spec
  conv_lhs => rw [hx,hy,Matrix.conjTranspose_mul,(leftRoot_herm y).eq]
  simp only [linkV,Matrix.mul_assoc]

theorem col_factor_entry {x y : CMatrix A} (hx : IsUnit x) (hy : IsUnit y)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (a d : A) :
    between (eigU x) (eigU y) ((u*v) • (x*yᴴ)) a d =
      Complex.ofReal (√(u^2*eigD x a) * √(v^2*eigD y d)) *
        between (eigU x) (eigU y) (linkV .col x y) a d := by
  have he (Z : CMatrix A) : between (eigU x) (eigU y) ((u*v) • Z) =
      (u*v) • between (eigU x) (eigU y) Z := by
    rw [between,between,Matrix.mul_smul,Matrix.smul_mul]
  rw [he,Matrix.smul_apply,Complex.real_smul,col_factor,between_right _ (eig_root hy),
    between_left _ (eig_root hx),Real.sqrt_mul (sq_nonneg u),Real.sqrt_mul (sq_nonneg v),
    Real.sqrt_sq hu.le,Real.sqrt_sq hv.le]
  push_cast
  ring

end StrongAdditivity.IntegralProbe
