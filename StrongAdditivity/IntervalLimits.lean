import StrongAdditivity.AverageFlux

/-! # Uniform limits of scalar tests and interval integrals -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
theorem tends_by_bound {f e : ℕ → ℝ} {a : ℝ}
    (he : Tendsto e atTop (𝓝 0)) (hb : ∀ n, |f n - a| ≤ e n) :
    Tendsto f atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (hb n).trans_lt hn

theorem interval_limit {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {e : ℕ → ℝ} {R : ℝ}
    (hr : 0 ≤ R) (hf : ∀ n, IntervalIntegrable (f n) volume (-R) R)
    (he : Tendsto e atTop (𝓝 0)) (hb : ∀ n t, |t| ≤ R → |f n t - g t| ≤ e n) :
    IntervalIntegrable g volume (-R) R ∧
    Tendsto (fun n => ∫ t in (-R)..R, f n t) atTop (𝓝 (∫ t in (-R)..R, g t)) := by
  have hR : -R ≤ R := by linarith
  have hi (n) : IntegrableOn (f n) (Ioc (-R) R) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp (hf n)
  have hg : IntervalIntegrable g volume (-R) R := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR]
    have hm : AEStronglyMeasurable g (volume.restrict (Ioc (-R) R)) := by
      refine aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact tends_by_bound he (fun n => hb n t (abs_le.mpr ⟨ht.1.le,ht.2⟩))
    apply ((hi 0).norm.add (integrableOn_const (C := e 0) (measure_Ioc_lt_top.ne))).mono' hm
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hh := hb 0 t (abs_le.mpr ⟨ht.1.le,ht.2⟩)
    simpa only [Pi.add_apply,Real.norm_eq_abs] using
      (show |g t| ≤ |f 0 t| + e 0 by
        rw [abs_le] at hh ⊢
        constructor <;> linarith [le_abs_self (f 0 t),neg_le_abs (f 0 t)])
  refine ⟨hg,?_⟩
  apply tends_by_bound (show Tendsto (fun n => e n * (2*R)) atTop (𝓝 0) by
    simpa only [zero_mul] using he.mul_const (2*R))
  intro n
  rw [← intervalIntegral.integral_sub (hf n) hg,← Real.norm_eq_abs,
    show 2*R = |R - -R| by rw [sub_neg_eq_add,abs_of_nonneg (by linarith),two_mul]]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Real.norm_eq_abs]
  rw [Set.uIoc_of_le hR] at ht
  exact hb n t (abs_le.mpr ⟨ht.1.le,ht.2⟩)

theorem Test.limit {I : Type} [DecidableEq I] {P : GainMap I → Prop}
    {f : ℕ → GainMap I → ℝ} {g : GainMap I → ℝ} {e : ℕ → ℝ}
    (hf : ∀ n, Test P (f n)) (he : Tendsto e atTop (𝓝 0))
    (hb : ∀ n S, P S → |f n S - g S| ≤ e n) : Test P g := by
  constructor
  intro U _ _ _ _ B E _ _ _ _ K q ho hu hk hq hp
  let S : U → GainMap I := fun x => ⟨B,E,K x,q x,ho x,hu x⟩
  have h (n : ℕ) : BoundedTest (fun x => f n (S x)) := (hf n).check K q ho hu hk hq hp
  constructor
  · apply measurable_of_tendsto_metrizable (fun n => (h n).measurable)
    exact tendsto_pi_nhds.mpr fun x => tends_by_bound he fun n => hb n _ (hp x)
  obtain ⟨b,hb'⟩ := (h 0).bound
  refine ⟨b+e 0,fun x => ?_⟩
  change |g (S x)| ≤ _
  have hm : |f 0 (S x) - g (S x)| ≤ e 0 := hb 0 _ (hp x)
  rw [abs_le] at hm ⊢
  constructor <;> linarith only [hm.1,hm.2,(abs_le.mp (hb' x)).1,(abs_le.mp (hb' x)).2]

end StrongAdditivity.IntegralProbe
