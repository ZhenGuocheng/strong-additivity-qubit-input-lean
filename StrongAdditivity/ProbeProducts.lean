import StrongAdditivity.ProbeMaps
import StrongAdditivity.ProbeInvertible

/-! # Block-diagonal representations of the two integral probes -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Kronecker
variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
variable {i k : I} (Y : I → CMatrix A) (z : Parameter)

def diagonalBlocks (Y : I → CMatrix A) (i k : I) (z : Parameter) :=
  labelOp (fun b => amp z b • Y (if b then k else i))

def rowProbe (Y : I → CMatrix A) (i k : I) (z : Parameter) :=
  (shear z ⊗ₖ (1 : CMatrix A)) * diagonalBlocks Y i k z

def colProbe (Y : I → CMatrix A) (i k : I) (z : Parameter) :=
  diagonalBlocks Y i k z * (root z ⊗ₖ (1 : CMatrix A))

omit [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] in
theorem diagonal_form (i k : I) :
    (2:ℝ) • (spot false (amp z false) ⊗ₖ Y i + spot true (amp z true) ⊗ₖ Y k) =
      diagonalBlocks Y i k z := by
  ext ⟨b,x⟩ ⟨e,y⟩
  cases b <;> cases e <;> simp [diagonalBlocks,spot,labelOp,Complex.real_smul] <;> ring

theorem row_form (h : i ≠ k) : (2 : ℝ) • combine (rowMap h z).K Y = rowProbe Y i k z := by
  simp only [rowMap,combine_slots,row,rowProbe,← diagonal_form,Matrix.mul_smul,
    Matrix.mul_add,← Matrix.mul_kronecker_mul,Matrix.one_mul]
  rfl

theorem col_form (h : i ≠ k) : (2 : ℝ) • combine (colMap h z).K Y = colProbe Y i k z := by
  simp only [colMap,combine_slots,column,colProbe,← diagonal_form,Matrix.smul_mul,
    Matrix.add_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one]
  rfl

omit [Fintype I] [DecidableEq I] in
theorem diagonal_unit (hu : ∀ l, IsUnit (Y l)) (i k : I) (c r : ℝ) :
    IsUnit (diagonalBlocks Y i k (coordinates (c,r))) := by
  apply unit_labels
  intro b
  apply unit_scale (hu _)
  cases b
  · exact (scales c r).1
  · exact (scales c r).2.1

omit [Fintype I] [DecidableEq I] in
theorem row_unit (hu : ∀ l, IsUnit (Y l)) (i k : I) (c r : ℝ) :
    IsUnit (rowProbe Y i k (coordinates (c,r))) :=
  (unit_tensor (unit_shear _)).mul (diagonal_unit Y hu i k c r)

omit [Fintype I] [DecidableEq I] in
theorem col_unit (hu : ∀ l, IsUnit (Y l)) (i k : I) (c r : ℝ) :
    IsUnit (colProbe Y i k (coordinates (c,r))) :=
  (diagonal_unit Y hu i k c r).mul (unit_tensor (unit_root _))

end StrongAdditivity.IntegralProbe
