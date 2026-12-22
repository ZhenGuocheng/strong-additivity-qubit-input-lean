import StrongAdditivity.LowerCurve
import StrongAdditivity.KernelAverage

/-! # From local symmetric inequalities to an interval bound -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set

theorem middle_max {f : ℝ → ℝ} {x a : ℝ} (ha : 0 < a)
    (hc : LowerCurve (fun t => f (x+t)) a) (hm : ∀ᶠ y in 𝓝 x, f y ≤ f x) : False := by
  have hh : ∀ᶠ t in 𝓝 (0:ℝ), f (x+t) ≤ f x :=
    (by simpa using! (continuous_const (y := x) |>.add continuous_id).tendsto 0 :
      Tendsto (fun t : ℝ => x+t) (𝓝 0) (𝓝 x)).eventually hm
  exact ha.not_ge (hc.nonpos (by simpa only [add_zero] using hh))

/-- A local lower bound at every interior point suffices, even when the radii
of the local inequalities are not uniform. -/
theorem lower_on_interval {f : ℝ → ℝ} {a t : ℝ} (ht : 0 ≤ t)
    (hf : ContinuousOn f (Icc (-t) t))
    (hl : ∀ x ∈ Ioo (-t) t, LowerCurve (fun y => f (x+y)) a) :
    f 0 + t^2*a ≤ (f t+f (-t))/2 := by
  rcases ht.eq_or_lt with he|ht
  · subst t; simp
  by_contra! h
  obtain ⟨b,hb,hb'⟩ := exists_between
    (show ((f t+f (-t))/2 - f 0) / t^2 < a from
      (div_lt_iff₀ (by positivity)).mpr (by linarith))
  rw [div_lt_iff₀ (by positivity)] at hb
  let c := (f t - f (-t)) / (2*t)
  let g (x : ℝ) := f x - x^2*b - c*x
  have he : c*t = (f t - f (-t))/2 := by unfold c; field_simp
  have hp : g t < g 0 := by dsimp [g]; linarith
  have hn : g (-t) < g 0 := by dsimp [g]; linarith
  obtain ⟨x,hx,hm⟩ := (isCompact_Icc (a := -t) (b := t)).exists_isMaxOn
    ⟨0,neg_nonpos.mpr ht.le,ht.le⟩ ((hf.sub ((continuous_id.pow 2).mul continuous_const).continuousOn).sub
      (continuous_const.mul continuous_id).continuousOn : ContinuousOn g _)
  have hx' : x ∈ Ioo (-t) t := by
    have hx₀ := hm (show (0:ℝ) ∈ Icc (-t) t from ⟨by linarith,ht.le⟩)
    exact ⟨hx.1.lt_of_ne (by rintro rfl; exact hn.not_ge hx₀),
      hx.2.lt_of_ne (by rintro rfl; exact hp.not_ge hx₀)⟩
  apply middle_max (f := g) (x := x) (sub_pos.mpr hb')
  · intro u hu
    filter_upwards [hl x hx' (u+b) (by linarith)] with y hy
    dsimp only [g] at *
    linarith
  filter_upwards [Icc_mem_nhds hx'.1 hx'.2] with y hy
  exact hm hy

end StrongAdditivity.IntegralProbe
