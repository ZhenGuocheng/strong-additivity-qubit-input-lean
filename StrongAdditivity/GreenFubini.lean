import StrongAdditivity.PositiveFubini
import StrongAdditivity.ParallelIntegral

/-! # The positive double integral for T and its two marginals -/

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

def doubleField (X E P : CMatrix A) (t z : ℝ) :=
  weight t * trPair P (greenGap X (t • E) z)

theorem double_meas (hx : 0 ≤ X) (he : 0 ≤ E) (P : CMatrix A) :
    AEStronglyMeasurable (Function.uncurry (doubleField X E P))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  let s := Ioi (0:ℝ) ×ˢ Ioi (0:ℝ)
  have hl : ContinuousOn (fun x : ℝ × ℝ => green X x.2) s :=
    inverse_continuous (continuousOn_const.add (continuous_snd.continuousOn.smul continuousOn_const))
      (fun _ h => shifted_pd hx h.2)
  have hr : ContinuousOn (fun x : ℝ × ℝ => green (X+x.1 • E) x.2) s :=
    inverse_continuous ((continuousOn_const.add
      (continuous_fst.continuousOn.smul continuousOn_const)).add
        (continuous_snd.continuousOn.smul continuousOn_const))
      (fun _ h => shifted_pd (add_nonneg hx (smul_nonneg (mem_Ioi.mp h.1).le he)) h.2)
  have hw : Measurable (fun x : ℝ × ℝ => weight x.1) := by
    unfold weight density
    fun_prop
  have hc := (pairing P).continuous.comp_continuousOn (hl.sub hr)
  rw [Measure.prod_restrict]
  have hm := hw.aestronglyMeasurable.mul
    (hc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
      (μ := (volume : Measure ℝ).prod volume))
  refine hm.congr ?_
  filter_upwards with x
  exact congrArg (weight x.1 * ·) (trPair_comm _ P)

theorem double_positive (hx : 0 ≤ X) (he : 0 ≤ E) {P : CMatrix A} (hp : 0 ≤ P)
    (ht : 0 < t) (hz : 0 < z) : 0 ≤ doubleField X E P t z := by
  refine mul_nonneg (weight_pos ht).le (trPair_nonneg hp (sub_nonneg.mpr ?_))
  exact pd_inv_antitone (shifted_pd hx hz) (shifted_pd (add_nonneg hx (smul_nonneg ht.le he)) hz)
    (add_le_add (le_add_of_nonneg_right (smul_nonneg ht.le he)) le_rfl)

theorem green_fubini (hx : X.PosDef) (he : 0 ≤ E) {P : CMatrix A} (hp : 0 ≤ P) :
    IntegrableOn (fun z => ∫ t in Ioi 0, doubleField X E P t z) (Ioi 0) ∧
    (∫ z in Ioi 0, ∫ t in Ioi 0, doubleField X E P t z) = trPair P (gradient X E) := by
  obtain ⟨hi,hg⟩ := gradient_half_pair hx he P
  rw [← hg]
  refine swap_half_line (double_meas hx.posSemidef.nonneg he P)
    (fun _ _ ht hz => double_positive hx.posSemidef.nonneg he hp ht hz) ?_ hi
  intro t ht
  obtain ⟨hj,hr⟩ := green_integral hx (smul_nonneg ht.le he) P
  exact ⟨hj.const_mul _,by rw [← hr,← integral_const_mul]; rfl⟩

end StrongAdditivity.IntegralProbe
