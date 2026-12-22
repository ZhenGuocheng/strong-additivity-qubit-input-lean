import StrongAdditivity.LinkComparison
import StrongAdditivity.TranslatedFlow

/-! # Multiplication and imaginary powers in root-weighted operator norm -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Harmonic Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {x y V T S Z : CMatrix A} {p c d : ℝ} {m : LinkKind}
open Frequency

theorem relative_product (hy : IsUnit y) (x z U V : CMatrix A) :
    relativeLink x z (U*V) = relativeLink x y U * relativeLink y z V := by
  rw [relativeLink,relativeLink,relativeLink]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (leftRoot y) (leftRoot y)⁻¹,root_left_cancel hy,Matrix.one_mul]

theorem power_mem (x : CMatrix A) (t : ℝ) : power (x*xᴴ) t ∈ unitary (CMatrix A) :=
  Unitary.mem_iff.mpr (flow_unit (logLeft_herm x) t)

set_option maxHeartbeats 600000 in
theorem relative_flow (hx : IsUnit x) (hy : IsUnit y) (V : CMatrix A) (t : ℝ) :
    ‖relativeLink x y (linkFlow x y V t)‖ = ‖relativeLink x y V‖ := by
  have he : relativeLink x y (linkFlow x y V t) =
      power (x*xᴴ) t * relativeLink x y V * power (y*yᴴ) (-t) := by
    have hh : (leftRoot x)⁻¹ * leftRoot x = 1 := mul_eq_one_comm.mp (root_left_cancel hx)
    have hu : leftRoot x * power (x*xᴴ) t = power (x*xᴴ) t * leftRoot x :=
      (power_root (gram_positive hx) t).symm
    have hv : power (y*yᴴ) (-t) * leftRoot y = leftRoot y * power (y*yᴴ) (-t) :=
      power_root (gram_positive hy) (-t)
    apply_fun (fun Z => leftRoot x * Z) using
      (show Function.Injective (fun Z => leftRoot x * Z) from
        Function.LeftInverse.injective (g := fun Z => (leftRoot x)⁻¹ * Z)
          (fun Z => by dsimp only; rw [← Matrix.mul_assoc,hh,Matrix.one_mul]))
    dsimp only
    rw [relative_link hx,linkFlow,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,
      Matrix.mul_assoc _ _ (relativeLink _ _ _),relative_link hx]
    simp only [Matrix.mul_assoc,hv]
  rw [he]
  exact (CStarRing.norm_mul_mem_unitary (power (x*xᴴ) t * relativeLink x y V)
    (power_mem y (-t))).trans (CStarRing.norm_mem_unitary_mul (relativeLink x y V) (power_mem x t))

theorem flow_compare (hx : IsUnit x) (hy : IsUnit y) (hp : 0 < p)
    (hg : comparableAt m p x y) (t : ℝ) :
    ‖relativeLink x y (linkFlow x y (linkV m x y) t)‖ ≤ √(p⁻¹) := by
  rw [relative_flow hx hy]
  exact relative_bound hx hp hg

end StrongAdditivity.IntegralProbe
