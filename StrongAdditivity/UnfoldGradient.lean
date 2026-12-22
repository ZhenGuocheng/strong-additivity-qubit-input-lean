import StrongAdditivity.GradientWeight
import StrongAdditivity.PenaltyGradient

/-! # The half-line representation of the continuous gradient -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E Z Q : CMatrix A} {r c δ : ℝ}

theorem gradient_half_line (hx : X.PosDef) (he : 0 ≤ E) :
    IntegrableOn (fun t : ℝ => weight t • logInc X (t • E)) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, weight t • logInc X (t • E)) = gradient X E := by
  have hc : ContinuousOn (fun t : ℝ => logInc X (t • E)) (Ioc 0 1) := by
    refine (CFC.continuousOn_log.comp (continuousOn_const.add
      (continuousOn_id.smul continuousOn_const)) ?_).sub continuousOn_const
    intro t ht
    have hp := hx.add_posSemidef (nonneg_iff_posSemidef.mp (smul_nonneg ht.1.le he))
    exact ⟨hp.isHermitian.isSelfAdjoint,hp.isUnit⟩
  have hi := step_integrable hx he
  have hl : IntegrableOn (fun t : ℝ => density t • logInc X (t • E)) (Ioc 0 1) := by
    refine Integrable.mono hi (measurable_density.aestronglyMeasurable.smul
      (hc.aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    obtain ⟨hp,hu⟩ := linkStep_order hx he ht.1
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (smul_le_smul_of_nonneg_left hu (density_pos ht.1).le)
      (smul_nonneg (density_pos ht.1).le hp)
  refine half_line (fun t : ℝ => logInc X (t • E)) hl ?_
  refine (hi.sub hl).congr ?_
  filter_upwards with t
  simp [stepField,linkStep,smul_add]

end StrongAdditivity.IntegralProbe
