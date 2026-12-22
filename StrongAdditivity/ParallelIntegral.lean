import StrongAdditivity.GradientWeight
import StrongAdditivity.ParallelSum
import StrongAdditivity.PenaltyTails

/-! # The weighted parallel sum and its integrable majorants -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}
variable {z b t w : ℝ}

theorem inverse_continuous {B : Type} [TopologicalSpace B] {s : Set B} {f : B → CMatrix A}
    (hc : ContinuousOn f s) (hp : ∀ x ∈ s, (f x).PosDef) :
    ContinuousOn (fun x => (f x)⁻¹) s := by
  intro x hx
  apply ContinuousAt.comp_continuousWithinAt (f := f) _ (hc x hx)
  apply continuousAt_matrix_inv
  rw [show (Ring.inverse (M₀ := ℂ)) = (Inv.inv : ℂ → ℂ) by
    funext z; exact Ring.inverse_eq_inv z]
  exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp (hp x hx).isUnit).ne_zero

theorem parallel_le (hx : 0 ≤ X) (hp : (X+E).PosDef) : parallelSum X E ≤ X := by
  have hn := hp.inv.posSemidef.conjTranspose_mul_mul_same X
  rw [(nonneg_iff_posSemidef.mp hx).isHermitian.eq] at hn
  exact sub_le_self _ hn.nonneg

theorem small_side {f : ℝ → CMatrix A} (hc : ContinuousOn f (Ioc 0 1))
    (hh : ∀ r ∈ Ioc (0:ℝ) 1, 0 ≤ f r ∧ f r ≤ r • X) :
    IntegrableOn (fun r => density r • f r) (Ioc 0 1) := by
  refine ((root_integrable zero_le_one).mul_const ‖X‖).mono'
    (measurable_density.aestronglyMeasurable.smul (hc.aestronglyMeasurable measurableSet_Ioc)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hs : t ≤ √t := by
    nlinarith [Real.sq_sqrt ht.1.le,Real.sqrt_nonneg t,ht.2,ht.1]
  obtain ⟨hp,hu⟩ := hh t ht
  have hl := CStarAlgebra.norm_le_norm_of_le_of_nonneg hu hp
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1] at hl
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (density_pos ht.1),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_right hs (norm_nonneg X))) (density_pos ht.1).le

theorem parallel_integrable (hx : X.PosDef) (he : 0 ≤ E) :
    IntegrableOn (fun t : ℝ => weight t • parallelSum X (t • E)) (Ioi 0) := by
  have hc {f : ℝ → ℝ} (hf : ContinuousOn f (Ioc 0 1)) (hp : ∀ r ∈ Ioc (0:ℝ) 1, 0 ≤ f r) :
      ContinuousOn (fun r => parallelSum X (f r • E)) (Ioc 0 1) := by
    have hi := inverse_continuous (continuousOn_const.add (hf.smul continuousOn_const))
      (fun r hr => hx.add_posSemidef (nonneg_iff_posSemidef.mp (smul_nonneg (hp r hr) he)))
    exact continuousOn_const.sub ((continuousOn_const.mul hi).mul continuousOn_const)
  refine (half_line (fun t : ℝ => parallelSum X (t • E)) ?_ ?_).1
  · refine small_side (X := E) (hc continuousOn_id fun _ h => h.1.le) ?_
    intro r hr
    have hn := smul_nonneg hr.1.le he
    have hd := hx.add_posSemidef (nonneg_iff_posSemidef.mp hn)
    refine ⟨parallelSum_nonneg hx hn,?_⟩
    rw [parallelSum_comm hd]
    exact parallel_le hn (by rwa [add_comm])
  · refine small_side (X := X) (continuousOn_id.smul
      (hc (continuousOn_id.inv₀ (fun _ h => h.1.ne')) fun _ h => inv_nonneg.mpr h.1.le)) ?_
    intro r hr
    have hn := smul_nonneg (inv_nonneg.mpr hr.1.le) he
    exact ⟨smul_nonneg hr.1.le (parallelSum_nonneg hx hn),
      smul_le_smul_of_nonneg_left (parallel_le hx.posSemidef.nonneg
        (hx.add_posSemidef (nonneg_iff_posSemidef.mp hn))) hr.1.le⟩

end StrongAdditivity.IntegralProbe
