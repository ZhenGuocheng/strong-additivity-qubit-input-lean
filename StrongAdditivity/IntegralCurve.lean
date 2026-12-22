import StrongAdditivity.KernelAverage
import StrongAdditivity.LowerCurve

/-! # Lower second variations of integrals with a common integrable lower bound -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
def symmetric (f : ℝ → ℝ) (s : ℝ) := ((f s + f (-s))/2 - f 0) / s^2

theorem symmetric_limit {f : ℝ → ℝ} {b : ℝ} (h : LowerCurve f b) :
    Tendsto (fun s => min b (symmetric f s)) (𝓝[≠] 0) (𝓝 b) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    obtain ⟨v,hv,hv'⟩ := exists_between hu
    filter_upwards [(h v hv').filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with s hs hn
    have hp : 0 < s^2 := sq_pos_of_ne_zero hn
    exact lt_min hu (hv.trans_le ((le_div_iff₀' hp).mpr (by linarith)))
  · exact fun _ hu => Eventually.of_forall fun _ => (min_le_left _ _).trans_lt hu

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {F : X → ℝ → ℝ} {a b : X → ℝ}

theorem symmetric_integral (hi : ∀ s, Integrable (fun x => F x s) μ) (s : ℝ) :
    Integrable (fun x => symmetric (F x) s) μ ∧
    (∫ x, symmetric (F x) s ∂μ) = symmetric (fun y => ∫ x, F x y ∂μ) s := by
  have ht : Integrable (fun x => (F x s + F x (-s))/2) μ := ((hi s).add (hi (-s))).div_const 2
  refine ⟨(ht.sub (hi 0)).div_const _,?_⟩
  simp only [symmetric,integral_div,integral_sub ht (hi 0),integral_add (hi s) (hi (-s))]

theorem lower_integral (hi : ∀ s, Integrable (fun x => F x s) μ)
    (ha : Integrable a μ) (hb : Integrable b μ)
    (hl : ∀ᵐ x ∂μ, LowerCurve (F x) (a x))
    (he : ∀ᶠ s in 𝓝[≠] (0 : ℝ), ∀ᵐ x ∂μ, b x ≤ symmetric (F x) s) :
    LowerCurve (fun s => ∫ x, F x s ∂μ) (∫ x, a x ∂μ) := by
  let g (s : ℝ) (x : X) := min (a x) (symmetric (F x) s)
  have hg (s) : Integrable (g s) μ :=
    ha.inf (symmetric_integral hi s).1
  have hlim : Tendsto (fun s => ∫ x, g s x ∂μ) (𝓝[≠] 0) (𝓝 (∫ x, a x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => |a x| + |b x|)
      (Eventually.of_forall fun s => (hg s).aestronglyMeasurable) _ (ha.abs.add hb.abs)
    · exact hl.mono fun _ hx => symmetric_limit hx
    filter_upwards [he] with s hs
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs,abs_le]
    unfold g
    constructor
    · exact le_min (by linarith [neg_le_abs (a x),abs_nonneg (b x)])
        (by linarith [neg_le_abs (b x),abs_nonneg (a x)])
    exact (min_le_left _ _).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _)))
  intro u hu
  filter_upwards [eventually_nhdsWithin_iff.mp (hlim.eventually (lt_mem_nhds hu))] with s hs
  by_cases hn : s = 0
  · subst s; simp
  have hh := (show u < ∫ x, g s x ∂μ from hs hn).trans_le
    (integral_mono (hg s) (symmetric_integral hi s).1 fun _ => min_le_right _ _)
  rw [(symmetric_integral hi s).2,symmetric,lt_div_iff₀' (sq_pos_of_ne_zero hn)] at hh
  linarith

end StrongAdditivity.IntegralProbe
