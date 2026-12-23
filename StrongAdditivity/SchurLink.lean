import StrongAdditivity.WindowGrowth
import StrongAdditivity.KernelLink

/-! # A rank-one link test using the common spectral gap -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X E W : CMatrix A} {L : ℝ}

/-- The average over signs upper-bounds this link by a quadratic term.
A nonzero kernel mismatch would instead force logarithmic growth. -/
theorem rank_one_link (x : PureVector A) (hpure : W*Wᴴ = x.state.matrix)
    (hx : 0 ≤ X) (he : 0 ≤ E) (hw : X*W = 0)
    (hb : ∀ s : ℝ, 0 < s → link (X+s • (W*Wᴴ)) E ≤ link X E + s*L) :
    E * W = 0 := by
  by_contra hn
  obtain ⟨c,hc,hg⟩ := window_growth x hpure hx he hw hn
  have hpos : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s := self_mem_nhdsWithin
  obtain ⟨s,hp,hl,hr⟩ := (hpos.and
    (hg.and (Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot (-(2*L/c)))))).exists
  have hs : 0 < s := hp
  have ht : 2*L/c < |Real.log s| := by
    have hh : Real.log s < -(2*L/c) := hr
    linarith only [hh,neg_le_abs (Real.log s)]
  have hw' := link_window hx he (smul_nonneg hs.le
    (posSemidef_self_mul_conjTranspose W).nonneg)
  linarith only [hw',hb s hs, hl (1/2) le_rfl,
    mul_lt_mul_of_pos_left ((div_lt_iff₀ hc).mp ht) hs]

end StrongAdditivity.IntegralProbe
