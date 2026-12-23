import StrongAdditivity.SpectralSplit
import StrongAdditivity.ScaledEntropy

/-! # The coefficient of the logarithmic term under a rank-one update -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

theorem schur_coefficient (hx : 0 ≤ X) (x : PureVector A)
    (h₀ : 0 < δ) (hδ : δ ≤ 1) (hg : δ • activePart X ≤ X) :
    Tendsto (fun s : ℝ => (g (X+s • x.state.matrix)-g X)/(s*Real.log s))
      (𝓝[>] 0) (𝓝 (trPair x.state.matrix (kerPart X))) := by
  let h := (nonneg_iff_posSemidef.mp hx).isHermitian
  have hb : ∀ᶠ s in 𝓝[>] (0:ℝ),
      0 ≤ s*trPair x.state.matrix (kerPart X) - emerging h x s ∧
      s*trPair x.state.matrix (kerPart X) - emerging h x s ≤ s^2 * (δ/2)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin,
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (half_pos h₀))] with s hs ht
    exact emerging_bounds hx h x h₀ hδ hg hs (le_of_lt ht)
  have hl := (live_limit hx h x).add (scaled_phi (scaled_linear hb))
  rw [zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [split_entropy hx h x (le_of_lt hs),add_div,Finset.sum_div]

theorem rank_one_coefficient (hx : 0 ≤ X) (x : PureVector A) :
    Tendsto (fun s : ℝ => (g (X+s • x.state.matrix)-g X)/(s*Real.log s))
      (𝓝[>] 0) (𝓝 (trPair x.state.matrix (kerPart X))) := by
  obtain ⟨δ,h₀,hδ,hg,_⟩ := active_gap hx
  exact schur_coefficient hx x h₀ hδ hg

end StrongAdditivity.IntegralProbe
