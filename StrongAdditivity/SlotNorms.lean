import StrongAdditivity.ProbeCorners

/-! # Norm-one embeddings and extraction of off-diagonal blocks -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X Y D Q : CMatrix (Bool × A)} {r c : ℝ}

def columnSlot (b : Bool) : Matrix (Bool × A) A ℂ :=
  Matrix.of fun x i => if x = (b,i) then 1 else 0

theorem slot_isometry (b : Bool) :
    (columnSlot b : Matrix (Bool × A) A ℂ)ᴴ * (columnSlot b : Matrix (Bool × A) A ℂ) = (1 : CMatrix A) := by
  ext i j
  simp [columnSlot,Matrix.mul_apply,Matrix.one_apply,eq_comm]

theorem slot_norm (b : Bool) : ‖(columnSlot b : Matrix (Bool × A) A ℂ)‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq,← Matrix.l2_opNorm_conjTranspose_mul_self,slot_isometry,one_pow]
  rcases isEmpty_or_nonempty A with h | h
  · rw [Subsingleton.elim (1 : CMatrix A) 0,norm_zero]; exact zero_le_one
  exact norm_one.le

theorem tile_slots (b e : Bool) (X : CMatrix (Bool × A)) :
    tile b e X = (columnSlot b)ᴴ * X * columnSlot e := by
  ext i j
  simp [tile,columnSlot,Matrix.mul_apply]

theorem tile_norm (b e : Bool) (X : CMatrix (Bool × A)) : ‖tile b e X‖ ≤ ‖X‖ := by
  rw [tile_slots]
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  apply le_trans (mul_le_of_le_one_right (norm_nonneg _) (slot_norm e))
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_of_le_one_left (norm_nonneg _) (slot_norm b)

def jump (A : Type) [Fintype A] [DecidableEq A] : CMatrix (Bool × A) :=
  columnSlot false * (columnSlot true)ᴴ

theorem jump_norm : ‖jump A‖ ≤ 1 := by
  unfold jump
  refine (Matrix.l2_opNorm_mul _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact (mul_le_of_le_one_right (norm_nonneg _) (slot_norm _)).trans (slot_norm _)

theorem tile_jump (b e : Bool) :
    tile b e (jump A) = if b = false ∧ e = true then 1 else 0 := by
  ext i j
  cases b <;> cases e <;> simp [tile,jump,columnSlot,Matrix.mul_apply,Matrix.one_apply,eq_comm]

theorem jump_square : jump A * jump A = 0 := by
  apply tile_ext
  intro b e
  cases b <;> cases e <;> simp [tile_mul,tile_jump] <;> rfl

theorem jump_diag_jump (f : Bool → CMatrix A) :
    jump A * labelOp f * jump A = 0 := by
  apply tile_ext
  intro b e
  cases b <;> cases e <;> simp [tile_mul,tile_jump,tile_label] <;> rfl

end StrongAdditivity.IntegralProbe
