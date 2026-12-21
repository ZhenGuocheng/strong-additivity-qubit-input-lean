import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # A second derivative test with a pointwise second derivative -/

namespace StrongAdditivity
open Set Filter Topology

theorem second_nonpos {f v : ℝ → ℝ} {x w : ℝ}
    (hf : ∀ t, HasDerivAt f (v t) t) (hv : HasDerivAt v w x)
    (hm : ∀ t, f t ≤ f x) : w ≤ 0 := by
  have hmax : IsLocalMax f x := Eventually.of_forall hm
  have hz := hmax.hasDerivAt_eq_zero (hf x)
  by_contra! hw
  have hs : ∀ᶠ y in 𝓝[>] x, 0 < slope v x y :=
    (hasDerivAt_iff_tendsto_slope.mp hv).mono_left
      (nhdsWithin_mono _ (show Ioi x ⊆ {x}ᶜ from fun _ h => ne_of_gt h)) |>.eventually (lt_mem_nhds hw)
  obtain ⟨y, hxy, hy⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hs
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f v hxy
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => hf t)
  have hp : 0 < slope v x c := hy hc
  rw [slope_def_field, hz, sub_zero, he] at hp
  exact not_lt.mpr (div_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hm y)) (sub_nonneg.mpr (le_of_lt hxy)))
    (sub_nonneg.mpr hc.1.le)) hp

end StrongAdditivity
