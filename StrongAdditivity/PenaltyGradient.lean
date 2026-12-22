import StrongAdditivity.StepBound
import StrongAdditivity.ProbeContinuity

/-! # The continuous penalty gradient T, folded at unit scale -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E Z Q : CMatrix A} {r c δ : ℝ}

def stepField (X E : CMatrix A) (r : ℝ) := density r • linkStep X E r

def gradient (X E : CMatrix A) := ∫ r in Ioc 0 1, stepField X E r

theorem step_cont (hx : X.PosDef) (he : 0 ≤ E) :
    ContinuousOn (linkStep X E) (Ioc 0 1) := by
  have hh {f : ℝ → ℝ} (hc : ContinuousOn f (Ioc 0 1))
      (hf : ∀ t ∈ Ioc (0:ℝ) 1, 0 ≤ f t) :
      ContinuousOn (fun t => logInc X (f t • E)) (Ioc 0 1) := by
    refine (CFC.continuousOn_log.comp (continuousOn_const.add
      (hc.smul continuousOn_const)) ?_).sub continuousOn_const
    intro t ht
    have hp := hx.add_posSemidef (nonneg_iff_posSemidef.mp (smul_nonneg (hf t ht) he))
    exact ⟨hp.isHermitian.isSelfAdjoint,hp.isUnit⟩
  exact (hh continuousOn_id (fun _ ht => ht.1.le)).add (continuousOn_id.smul
    (hh (continuousOn_id.inv₀ fun _ ht => ht.1.ne') (fun _ ht => inv_nonneg.mpr ht.1.le)))

theorem step_integrable (hx : X.PosDef) (he : 0 ≤ E) :
    IntegrableOn (stepField X E) (Ioc 0 1) := by
  rcases isEmpty_or_nonempty A with h | h
  ·
    have h₀ : stepField X E = 0 := Subsingleton.elim _ _
    rw [h₀]
    exact integrable_zero _ _ _
  obtain ⟨b,hb,hb'⟩ := (CFC.exists_pos_algebraMap_le_iff X hx.isHermitian.isSelfAdjoint).mpr
    (fun _ hh => hx.isStrictlyPositive.spectrum_pos hh)
  rw [Algebra.algebraMap_eq_smul_one] at hb'
  refine ((root_integrable zero_le_one).const_mul (2*(‖E‖/b)+2)).mono'
    (measurable_density.aestronglyMeasurable.smul
      ((step_cont hx he).aestronglyMeasurable measurableSet_Ioc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  simp only [stepField,norm_smul,Real.norm_eq_abs,abs_of_pos (density_pos ht.1)]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (step_norm hx he ht (by positivity)
    (relative_floor hb hb' he)) (density_pos ht.1).le

theorem gradient_nonneg (hx : X.PosDef) (he : 0 ≤ E) : 0 ≤ gradient X E := by
  unfold gradient
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  obtain ⟨hl,hu⟩ := linkStep_order hx he ht.1
  exact smul_nonneg (density_pos ht.1).le (hl.trans hu)

omit [DecidableEq A] in
def pairing (Z : CMatrix A) : CMatrix A →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => trPair X Z
      map_add' := fun X Y => trPair_add_left X Y Z
      map_smul' := fun r X => trPair_smul_left X Z r }

theorem gradient_pair (hx : X.PosDef) (he : 0 ≤ E) (Z : CMatrix A) :
    IntegrableOn (fun t => density t * trPair (linkStep X E t) Z) (Ioc 0 1) ∧
    trPair (gradient X E) Z = ∫ t in Ioc 0 1, density t * trPair (linkStep X E t) Z := by
  have hi := step_integrable hx he
  have heq : (fun t => density t * trPair (linkStep X E t) Z) =
      (fun t => pairing Z (stepField X E t)) :=
    funext fun t => (trPair_smul_left _ Z _).symm
  rw [heq]
  exact ⟨(pairing Z).integrable_comp hi, ((pairing Z).integral_comp_comm hi).symm⟩

end StrongAdditivity.IntegralProbe
