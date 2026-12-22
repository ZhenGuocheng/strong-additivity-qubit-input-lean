import StrongAdditivity.LinkMultiplier
import StrongAdditivity.PairCoordinates

/-! # Comparing the two root-weighted polar connectors -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Harmonic Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {x y V T S Z : CMatrix A} {p c d : ℝ} {m : LinkKind}

def relativeLink (x y V : CMatrix A) := (leftRoot x)⁻¹ * V * leftRoot y

theorem root_left_cancel (hx : IsUnit x) : leftRoot x * (leftRoot x)⁻¹ = 1 := by
  have h : IsUnit (leftRoot x) := by
    apply isUnit_of_mul_isUnit_left (y := leftRoot x)
    rw [leftRoot_sq]
    exact (gram_positive hx).isUnit
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

theorem relative_link (hx : IsUnit x) (y V : CMatrix A) :
    leftRoot x * relativeLink x y V = V * leftRoot y := by
  rw [relativeLink,← Matrix.mul_assoc,← Matrix.mul_assoc,root_left_cancel hx,Matrix.one_mul]

theorem polar_root (x : CMatrix A) :
    leftRoot x = x * ((polar_form x).choose : CMatrix A)ᴴ := by
  let U := (polar_form x).choose
  have hh : x = leftRoot x * (U : CMatrix A) := (polar_form x).choose_spec
  change _ = x * (U : CMatrix A)ᴴ
  conv_rhs => rw [hh,Matrix.mul_assoc,show (U : CMatrix A) * (U : CMatrix A)ᴴ = 1 from U.2.2,
    Matrix.mul_one]

theorem row_relative (hx : IsUnit x) (y : CMatrix A) :
    ‖relativeLink x y (linkV .row x y)‖ = ‖x⁻¹*y‖ := by
  let U := (polar_form x).choose
  let W := (polar_form y).choose
  have hi : (leftRoot x)⁻¹ = (U : CMatrix A)*x⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [polar_root,← Matrix.mul_assoc,Matrix.mul_assoc (U : CMatrix A) x⁻¹ x,
      Matrix.nonsing_inv_mul x ((Matrix.isUnit_iff_isUnit_det _).mp hx),Matrix.mul_one]
    exact U.2.2
  rw [relativeLink,linkV,Matrix.mul_one,hi,polar_root y,← Matrix.mul_assoc,
    Matrix.mul_assoc (U : CMatrix A) x⁻¹ y]
  exact unmixed_norm U W _

theorem col_relative (hx : IsUnit x) (y : CMatrix A) :
    relativeLink x y (linkV .col x y) = (y*x⁻¹)ᴴ := by
  let U := (polar_form x).choose
  have he (z : CMatrix A) : ((polar_form z).choose : CMatrix A)ᴴ * leftRoot z = zᴴ := by
    have hh := congrArg Matrix.conjTranspose (show z = leftRoot z *
      ((polar_form z).choose : CMatrix A) from (polar_form z).choose_spec)
    rw [Matrix.conjTranspose_mul,(leftRoot_herm z).eq] at hh
    exact hh.symm
  have hg : (leftRoot x)⁻¹ * (U : CMatrix A) = (x⁻¹)ᴴ := by
    have hh : leftRoot x * (x⁻¹)ᴴ = (U : CMatrix A) := by
      have ht : (U : CMatrix A) * xᴴ = leftRoot x := by
        rw [← he x,← Matrix.mul_assoc,
          show (U : CMatrix A) * ((polar_form x).choose : CMatrix A)ᴴ = 1 from U.2.2,
          Matrix.one_mul]
      conv_lhs => rw [← ht,Matrix.mul_assoc,← Matrix.conjTranspose_mul,
        Matrix.nonsing_inv_mul x ((Matrix.isUnit_iff_isUnit_det _).mp hx),Matrix.conjTranspose_one,
        Matrix.mul_one]
    rw [← hh,← Matrix.mul_assoc,mul_eq_one_comm.mp (root_left_cancel hx),Matrix.one_mul]
  rw [relativeLink,linkV,← Matrix.mul_assoc,Matrix.mul_assoc _ _ (leftRoot y),he y,
    Matrix.conjTranspose_mul]
  exact congrArg (fun Z => Z * yᴴ) hg

end StrongAdditivity.IntegralProbe
