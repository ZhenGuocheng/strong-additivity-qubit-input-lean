import StrongAdditivity.ProbeResidual

/-! # Both unscaled integrands of the probe estimate -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype A] [DecidableEq A]
    {i k : I} {Y N : I → CMatrix A}

/-- The squared Hilbert–Schmidt norm for a row link. -/
def rowSquare (Y N : I → CMatrix A) (i k : I) (z : Parameter) :=
  hsSq (defect (fun Z => rowProbe Z i k z) Y N i k)

/-- The squared Hilbert–Schmidt norm for a column link. -/
def colSquare (Y N : I → CMatrix A) (i k : I) (z : Parameter) :=
  hsSq (defect (fun Z => colProbe Z i k z) Y N i k)

omit [DecidableEq A] in
theorem scale_sq (X : CMatrix A) : hsSq ((2:ℝ) • X) = 4 * hsSq X := by
  rw [← HS_sq,HS_smul,← HS_sq,mul_pow,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  norm_num

variable [Fintype I] [DecidableEq I] (h : i ≠ k) (hu : ∀ l, IsUnit (Y l))

include hu h

theorem row_square (hn : N k = N i) (p : ℝ × ℝ) :
    rowSquare Y N i k (coordinates p) =
      4 * hsSq ((rowMap h (coordinates p)).residual Y (act N Y)) := by
  have he := defect_eq (fun Z => row_form Z (coordinates p) h)
    (row_unit Y hu i k p.1 p.2) (row_respects (coordinates p) h hn)
  rw [rowSquare,he,scale_sq]
  rfl

theorem col_square (N : I → CMatrix A) (p : ℝ × ℝ) :
    colSquare Y N i k (coordinates p) =
      4 * hsSq ((colMap h (coordinates p)).residual Y (act N Y)) := by
  have he := defect_eq (fun Z => col_form Z (coordinates p) h)
    (col_unit Y hu i k p.1 p.2) (col_respects (N := N) (coordinates p) h)
  rw [colSquare,he,scale_sq]
  rfl

end StrongAdditivity.IntegralProbe
