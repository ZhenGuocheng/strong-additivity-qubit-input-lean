import StrongAdditivity.GreenHalfLine
import StrongAdditivity.UnfoldGradient
import Mathlib.MeasureTheory.Integral.Prod

/-! # Interchange on the positive quadrant by a known nonnegative marginal -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set

theorem swap_half_line {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : AEStronglyMeasurable (Function.uncurry f)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))))
    (hp : ∀ t z, 0 < t → 0 < z → 0 ≤ f t z)
    (hi : ∀ t, 0 < t → IntegrableOn (f t) (Ioi 0) ∧ (∫ z in Ioi 0, f t z) = g t)
    (hg : IntegrableOn g (Ioi 0)) :
    IntegrableOn (fun z => ∫ t in Ioi 0, f t z) (Ioi 0) ∧
    (∫ z in Ioi 0, ∫ t in Ioi 0, f t z) = ∫ t in Ioi 0, g t := by
  have hj := (integrable_prod_iff hf).mpr (by
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact (hi t ht).1
    refine Integrable.congr hg ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [← (hi t ht).2]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    exact (Real.norm_of_nonneg (hp t z ht hz)).symm)
  refine ⟨hj.integral_prod_right,?_⟩
  rw [← integral_integral_swap (f := f) hj]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (hi t ht).2

open scoped Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A]
    {X E T H : CMatrix A} {s r L : ℝ}

theorem gradient_half_pair (hx : X.PosDef) (he : 0 ≤ E) (P : CMatrix A) :
    IntegrableOn (fun t : ℝ => weight t * trPair P (logInc X (t • E))) (Ioi 0) ∧
    (∫ t : ℝ in Ioi 0, weight t * trPair P (logInc X (t • E))) = trPair P (gradient X E) := by
  obtain ⟨hi,heq⟩ := gradient_half_line hx he
  have hf : (fun t : ℝ => weight t * trPair P (logInc X (t • E))) =
      fun t => pairing P (weight t • logInc X (t • E)) := by
    ext t
    change _ = trPair _ P
    rw [trPair_comm _ P,trPair_smul]
  rw [hf,trPair_comm P,← heq]
  exact ⟨(pairing P).integrable_comp hi,(pairing P).integral_comp_comm hi⟩

end StrongAdditivity.IntegralProbe
