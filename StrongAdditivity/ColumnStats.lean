import StrongAdditivity.ColumnData
import StrongAdditivity.BlochScale

/-! # Positivity and trace constraints for sums of block columns -/

noncomputable section
namespace StrongAdditivity.Columns
open Set Filter Topology

open Bloch Binary Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {J : Type} [Fintype J]

theorem mass_sum (v : J → Q) : massQ (∑ i, v i) = ∑ i, massQ (v i) := by
  simp only [massQ,Prod.fst_sum]

theorem diag_sum (v : J → Q) (i : Bit) :
    diagonalQ (∑ j, v j) i = ∑ j, diagonalQ (v j) i := by
  fin_cases i <;> simp [diagonalQ,diff,massQ,Prod.snd_sum,Prod.fst_sum,
    ← Finset.sum_div,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem cone_sum (v : J → Q) (h : ∀ i, cone (v i) ∧ 0 ≤ off (v i)) :
    cone (∑ i, v i) ∧ 0 ≤ off (∑ i, v i) := by
  classical
  suffices ∀ s : Finset J, cone (∑ i ∈ s, v i) ∧ 0 ≤ off (∑ i ∈ s, v i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp [cone,rad,massQ,off,diff]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact ⟨(h i).1.add ih.1,add_nonneg (h i).2 ih.2⟩

theorem diag_smul (r : ℝ) (A : Q) (i : Bit) :
    diagonalQ (r • A) i = r * diagonalQ A i := by
  fin_cases i <;> simp [diagonalQ,massQ,diff] <;> ring

variable {A B : Type} [Fintype A] [Fintype B]

theorem qubit_cone (Y : J → Block A B) (w : J → ℝ) (hw : 0 ≤ w) :
    cone (qubitStat Y w) ∧ 0 ≤ off (qubitStat Y w) := by
  apply cone_sum (fun j => w j • vector (Y j))
  intro j
  refine ⟨?_,mul_nonneg (hw j) (column_nn _ _)⟩
  rw [cone,rad_scale (hw j)]
  exact mul_le_mul_of_nonneg_left
    (column_cone (blockMass_nn (Y j) 0) (blockMass_nn (Y j) 1)) (hw j)

theorem qubit_mass (Y : J → Block A B) (w : J → ℝ) :
    massQ (qubitStat Y w) = (matrixStat Y w).trace.re := by
  change massQ (∑ i, w i • vector (Y i)) =
    (∑ i, w i • (Y i * (Y i)ᴴ)).trace.re
  rw [mass_sum,trace_sum,Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change w i * massQ (vector (Y i)) = _
  rw [trace_smul,vector_mass,Complex.smul_re,smul_eq_mul,hsSq]

theorem qubit_diag (Y : J → Block A B) (w : J → ℝ) :
    diagonalQ (qubitStat Y w) = diagMass (matrixStat Y w) := by
  funext i
  change diagonalQ (∑ j, w j • vector (Y j)) i =
    diagMass (∑ j, w j • (Y j * (Y j)ᴴ)) i
  simp only [diag_sum,diag_smul,vector_diag,diagMass,Matrix.sum_apply,Matrix.smul_apply,
    Complex.re_sum,Complex.smul_re,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_comm

end StrongAdditivity.Columns
