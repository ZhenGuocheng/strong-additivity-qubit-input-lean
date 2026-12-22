import StrongAdditivity.SlotNorms

/-! # Nilpotent shear and covariance on the two labels -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y D Q : CMatrix (Bool × A)} {r c : ℝ}

omit [Fintype A] in
theorem tile_one (b e : Bool) :
    tile b e (1 : CMatrix (Bool × A)) = if b=e then 1 else 0 := by
  ext i j
  cases b <;> cases e <;> simp [tile,Matrix.one_apply]

omit [Fintype A] in
theorem tile_tensor (b e : Bool) (Q : CMatrix Bool) :
    tile b e (Q ⊗ₖ (1 : CMatrix A)) = Q b e • (1 : CMatrix A) := by
  ext i j
  simp [tile]

theorem shear_tensor (z : Parameter) :
    shear z ⊗ₖ (1 : CMatrix A) = 1 + mix z • jump A := by
  apply tile_ext
  intro b e
  cases b <;> cases e <;> simp [tile_tensor,tile_one,tile_jump,shear,Complex.coe_smul]

theorem shear_cancel (z : Parameter) :
    (1 - mix z • jump A) * (shear z ⊗ₖ (1 : CMatrix A)) = 1 := by
  rw [shear_tensor,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_add,Matrix.mul_one,
    Matrix.smul_mul,Matrix.mul_smul,jump_square,smul_zero,smul_zero,add_zero,add_sub_cancel_right]

theorem shear_comm (z : Parameter) (N : CMatrix A) :
    labelOp (fun _ : Bool => N) * (shear z ⊗ₖ (1 : CMatrix A)) =
      (shear z ⊗ₖ (1 : CMatrix A)) * labelOp (fun _ : Bool => N) := by
  apply tile_ext
  intro b e
  rw [tile_left,tile_right,tile_tensor,Matrix.mul_smul,Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]

theorem root_tensor (z : Parameter) :
    (root z ⊗ₖ (1 : CMatrix A)) * (root z ⊗ₖ (1 : CMatrix A))ᴴ =
    1 + mix z • (jump A + (jump A)ᴴ) := by
  rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
    root_gram,Matrix.one_mul]
  apply tile_ext
  intro b e
  cases b <;> cases e <;>
    simp [tile_tensor,tile_one,tile_jump,correlation,Complex.coe_smul]

theorem jump_second (f : Bool → CMatrix A) :
    jump A * labelOp f * (jump A)ᴴ = labelOp (fun b => if b then 0 else f true) := by
  apply tile_ext
  intro b e
  cases b <;> cases e <;> simp [tile_mul,tile_jump,tile_label]

end StrongAdditivity.IntegralProbe
