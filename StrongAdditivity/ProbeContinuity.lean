import StrongAdditivity.ProbeProducts
import StrongAdditivity.JointMaps
import StrongAdditivity.LogOrder

/-! # Continuity of the probes and their logarithms at finite parameters -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open scoped Matrix.Norms.L2Operator Kronecker
variable {I A : Type} [Fintype A] [DecidableEq A] (Y : I → CMatrix A) (i k : I)

omit [Fintype A] [DecidableEq A] in
theorem continuous_diagonal : Continuous (diagonalBlocks Y i k) := by
  refine continuous_matrix fun ⟨b,x⟩ ⟨d,y⟩ => ?_
  simp only [diagonalBlocks,labelOp,of_apply,Matrix.smul_apply]
  split_ifs <;> fun_prop

omit [Fintype A] in
theorem tensor_cont {L : Parameter → CMatrix Bool} (hl : Continuous L) :
    Continuous fun z => L z ⊗ₖ (1 : CMatrix A) := by
  refine continuous_matrix fun ⟨b,x⟩ ⟨d,y⟩ => ?_
  simp only [Matrix.kroneckerMap_apply]
  exact (((continuous_apply d).comp ((continuous_apply b).comp hl))).mul continuous_const

theorem continuous_horizontal : Continuous (rowProbe Y i k) :=
  (tensor_cont continuous_shear).matrix_mul (continuous_diagonal Y i k)

theorem continuous_vertical : Continuous (colProbe Y i k) :=
  (continuous_diagonal Y i k).matrix_mul (tensor_cont continuous_root)

theorem continuous_logLeft {X : Type} [TopologicalSpace X] {V : X → CMatrix A}
    (hc : Continuous V) (hu : ∀ x, IsUnit (V x)) :
    Continuous (fun x => logLeft (V x)) :=
  CFC.continuousOn_log.comp_continuous (hc.matrix_mul hc.matrix_conjTranspose)
    (fun x => ⟨(gram_positive (hu x)).isHermitian.isSelfAdjoint,(gram_positive (hu x)).isUnit⟩)

omit [DecidableEq A] in
theorem continuous_sq : Continuous (hsSq (A := A) (B := A)) :=
  Complex.continuous_re.comp
    (continuous_id.matrix_mul continuous_id.matrix_conjTranspose).matrix_trace

end StrongAdditivity.IntegralProbe
