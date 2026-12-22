import StrongAdditivity.ProbeSquare
import StrongAdditivity.ProbeContinuity

/-! # Measurability of the squared residual on the whole integration strip -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype A] [DecidableEq A] (Y N : I → CMatrix A) (i k : I)

theorem continuous_defect {F : (I → CMatrix A) → Parameter → CMatrix (Bool × A)}
    (hf : ∀ Z, Continuous (F Z))
    (hu : ∀ p, IsUnit (F Y (coordinates p))) :
    Continuous fun p => hsSq (defect (fun Z => F Z (coordinates p)) Y N i k) := by
  have hm := (hf Y).comp continuous_coordinates
  have hl := continuous_logLeft hm hu
  have hc := continuous_const (y := labelOp (liftPair N i k)) (X := ℝ × ℝ)
  have hv := (hl.matrix_mul hc).sub (hc.matrix_mul hl)
  exact continuous_sq.comp ((hv.matrix_mul hm).sub
    ((hf (omegaBlocks Y (act N Y))).comp continuous_coordinates))

variable (hu : ∀ l, IsUnit (Y l))
include hu

theorem continuous_rowSquare : Continuous fun p => rowSquare Y N i k (coordinates p) :=
  continuous_defect Y N i k (fun Z => continuous_horizontal Z i k)
    (fun p => row_unit Y hu i k p.1 p.2)

theorem continuous_colSquare : Continuous fun p => colSquare Y N i k (coordinates p) :=
  continuous_defect Y N i k (fun Z => continuous_vertical Z i k)
    (fun p => col_unit Y hu i k p.1 p.2)

end StrongAdditivity.IntegralProbe
