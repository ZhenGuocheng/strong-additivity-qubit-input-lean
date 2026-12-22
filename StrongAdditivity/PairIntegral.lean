import StrongAdditivity.PenaltyPairs
import StrongAdditivity.IntegralCurve
import StrongAdditivity.CurveInterval
import StrongAdditivity.PhaseGram

/-! # A continuous unordered link and its quadratic path -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E Z Q : CMatrix A} {r c δ : ℝ}

def gainBoth (X E : CMatrix A) (r : ℝ) :=
  mixGain X (r • E) + mixGain E (r • X)

def link (X E : CMatrix A) := ∫ r in Ioc 0 1, density r * gainBoth X E r

theorem link_comm (X E : CMatrix A) : link X E = link E X := by
  unfold link
  exact integral_congr_ae (Eventually.of_forall fun t => by simp only [gainBoth,add_comm])

theorem one_integrable (hx : 0 ≤ X) (he : 0 ≤ E) :
    IntegrableOn (fun t => density t * mixGain X (t • E)) (Ioc 0 1) := by
  refine (dominated_root (c := 2*(X.trace.re+E.trace.re)) (f := fun t => mixGain X (t • E))
    zero_le_one le_rfl ?_ ?_).1
  · have hc : Continuous (fun t : ℝ => mixGain X (max 0 t • E)) :=
      continuous_mixGain continuous_const ((continuous_const.max continuous_id).smul continuous_const)
        (fun _ => hx) (fun _ => smul_nonneg (le_max_left _ _) he)
    apply hc.aestronglyMeasurable.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [max_eq_right ht.1.le]
  intro t ht
  rw [abs_of_nonneg (mixGain_nonneg hx (smul_nonneg ht.1.le he))]
  exact (mixGain_le hx he ht.1 ht.2).trans_eq (by ring)

theorem both_integrable (hx : 0 ≤ X) (he : 0 ≤ E) :
    IntegrableOn (fun t => density t * gainBoth X E t) (Ioc 0 1) := by
  simp only [gainBoth,mul_add]
  exact (one_integrable hx he).add (one_integrable he hx)

theorem both_cont (h : ∀ s, 0 ≤ parabola X Z Q s) (he : 0 ≤ E) (hr : 0 < r) :
    Continuous (fun t => gainBoth (parabola X Z Q t) E r) := by
  have hc : Continuous (parabola X Z Q) := continuous_iff_continuousAt.mpr fun t =>
    (deriv_parabola X Z Q t).continuousAt
  exact (continuous_mixGain hc continuous_const h (fun _ => smul_nonneg hr.le he)).add
    (continuous_mixGain continuous_const ((continuous_const (y := r)).smul hc) (fun _ => he)
      (fun t => smul_nonneg hr.le (h t)))

omit [Fintype A] [DecidableEq A] in
theorem parabola_shift (X Z Q : CMatrix A) (s t : ℝ) :
    parabola X Z Q (s+t) = parabola (parabola X Z Q s) (Z + (2*s) • Q) Q t := by
  unfold parabola
  module

def curvature (X Z Q : CMatrix A) (s : ℝ) :=
  Q - (Z + (2*s) • Q) * (parabola X Z Q s)⁻¹ * (Z + (2*s) • Q)

theorem curvature_bound (h : ∀ s, (parabola X Z Q s).PosDef) :
    ∃ B : ℝ, ∀ s ∈ Icc (-1:ℝ) 1, ‖curvature X Z Q s‖ ≤ B := by
  have hc : Continuous (parabola X Z Q) := continuous_iff_continuousAt.mpr fun t =>
    (deriv_parabola X Z Q t).continuousAt
  have hi : Continuous (fun s => (parabola X Z Q s)⁻¹) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    apply ContinuousAt.comp (f := parabola X Z Q) _ (hc.continuousAt)
    apply continuousAt_matrix_inv
    rw [show (Ring.inverse (M₀ := ℂ)) = (Inv.inv : ℂ → ℂ) by
      funext z; exact Ring.inverse_eq_inv z]
    exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (h t).isUnit).ne_zero
  have hz : Continuous (fun s : ℝ => Z + (2*s) • Q) := by fun_prop
  exact isCompact_Icc.exists_bound_of_continuousOn
    (continuous_const.sub ((hz.matrix_mul hi).matrix_mul hz)).continuousOn

end StrongAdditivity.IntegralProbe
