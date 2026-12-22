import StrongAdditivity.ColumnData
import StrongAdditivity.BinaryIncrement

/-! # Placing two block columns into the binary estimate -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch Binary Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A B J : Type} [Fintype A] [DecidableEq A] [Fintype B] [Fintype J]

def array (Y : J → Block A B) : Matrix (Bit × A) (J × B) ℂ :=
  Matrix.of fun i j => Y j.1 i j.2

omit [DecidableEq A] [Fintype A] in
theorem array_prod (Y : J → Block A B) :
    array Y * (array Y)ᴴ = ∑ j, Y j * (Y j)ᴴ := by
  ext a b
  simp only [Matrix.sum_apply,Matrix.mul_apply,conjTranspose_apply,
    Fintype.sum_prod_type,array,Matrix.of_apply]

omit [Fintype A] [DecidableEq A] [Fintype B] in
theorem array_cell (Y : Bit → Block A B) (p : Cell) :
    cell (array Y) p = strip (Y p.2) p.1 := rfl

omit [DecidableEq A] in
theorem array_mass (Y : Bit → Block A B) (j : Bit) :
    col (cellMass (array Y)) j = vector (Y j) := rfl

omit [DecidableEq A] in
theorem array_qubit (Y : Bit → Block A B) :
    gram (cellMass (array Y)) = vector (Y 0) + vector (Y 1) := rfl

theorem array_cells (Y : Bit → Block A B) :
    cells (cellMass (array Y)) - localSum (array Y) = offset (Y 0) + offset (Y 1) := by
  rw [cells,localSum,← Finset.sum_sub_distrib,Fintype.sum_prod_type,Finset.sum_comm,
    Fin.sum_univ_two]
  rfl

omit [DecidableEq A] [Fintype A] in
theorem array_gram (Y : Bit → Block A B) :
    array Y * (array Y)ᴴ = Y 0 * (Y 0)ᴴ + Y 1 * (Y 1)ᴴ := by
  rw [array_prod,Fin.sum_univ_two]

theorem point_of_reg {A : Q} (ha : Reg A) :
    good (diagonalQ A) ∧ off A ∈ Ioo 0 (cap (diagonalQ A)) := by
  have hz : |diff A| ≤ rad A := by
    apply le_of_sq_le_sq _ (rad_nn _)
    rw [sq_abs,rad_sq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h : good (diagonalQ A) := by
    obtain ⟨h1,h2⟩ := abs_lt.mp (hz.trans_lt ha.2)
    intro i
    fin_cases i <;> simp [diagonalQ] <;> linarith
  refine ⟨h,ha.1,?_⟩
  have he := aux_gap h.nn (off A)
  rw [read_diagonal] at he
  exact lt_of_not_ge fun h' => by
    linarith only [he,pow_le_pow_left₀ (cap_nn _) h' 2,
      sq_lt_sq' (by linarith [rad_nn A,ha.mass]) ha.2]

end StrongAdditivity.Columns
