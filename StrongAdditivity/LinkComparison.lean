import StrongAdditivity.RootConnector

/-! # Consequence of the Gram comparison for either sign of the half power -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation.Samples Harmonic Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {x y V T S Z : CMatrix A} {p c d : ℝ} {m : LinkKind}

theorem link_unit (m : LinkKind) (x y : CMatrix A) :
    linkV m x y ∈ unitary (CMatrix A) := by
  cases m
  · exact one_mem _
  · exact mul_mem (polar_form x).choose.2 (star (polar_form y).choose).2

theorem link_adjoint (m : LinkKind) (x y : CMatrix A) : (linkV m x y)ᴴ = linkV m y x := by
  cases m <;> simp [linkV]

theorem root_inverse_adj (hx : IsUnit x) :
    ((leftRoot x)⁻¹)ᴴ = (leftRoot x)⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  have he := congrArg Matrix.conjTranspose (root_left_cancel hx)
  rwa [Matrix.conjTranspose_mul,(leftRoot_herm x).eq,Matrix.conjTranspose_one] at he

def comparableAt (m : LinkKind) (p : ℝ) (x y : CMatrix A) : Prop :=
  match m with
  | .row => p • (y*yᴴ) ≤ x*xᴴ
  | .col => p • (yᴴ*y) ≤ xᴴ*x

theorem relative_bound (hx : IsUnit x) (hp : 0 < p) (hg : comparableAt m p x y) :
    ‖relativeLink x y (linkV m x y)‖ ≤ √(p⁻¹) := by
  cases m
  · rw [row_relative hx]
    exact row_change_bound hx hp hg
  · rw [col_relative hx,Matrix.l2_opNorm_conjTranspose]
    exact col_change_bound hx hp hg

theorem weightedV (hx : IsUnit x) (hy : IsUnit y) (hp : 0 < p)
    (hg : comparableAt m p x y) (hh : comparableAt m p y x) :
    ‖(leftRoot x)⁻¹ * linkV m x y * leftRoot y‖ ≤ √(p⁻¹) ∧
    ‖leftRoot x * linkV m x y * (leftRoot y)⁻¹‖ ≤ √(p⁻¹) := by
  refine ⟨relative_bound hx hp hg,?_⟩
  rw [← Matrix.l2_opNorm_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    link_adjoint,root_inverse_adj hy,(leftRoot_herm x).eq,← Matrix.mul_assoc]
  exact relative_bound hy hp hh

theorem hs_root (x : CMatrix A) : HS (leftRoot x) = HS x := by
  simpa using leftRoot_hs x 1

theorem root_link_hs (m : LinkKind) (x y : CMatrix A) :
    HS (leftRoot x * linkV m x y) = HS x := by
  rw [← hs_root x]
  apply (HS_sqrt _).trans
  rw [HS_sqrt,hsSq,hsSq,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (linkV _ _ _),
    show linkV m x y * (linkV m x y)ᴴ = 1 from (link_unit m x y).2,Matrix.one_mul]

end StrongAdditivity.IntegralProbe
