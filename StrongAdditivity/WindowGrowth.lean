import StrongAdditivity.WindowGap
import StrongAdditivity.SchurCoefficient
import StrongAdditivity.EntropyOrder

/-! # Uniform logarithmic growth of the link penalty -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A]
  {X Y P Q T V W : CMatrix A} {a b s r δ μ : ℝ}

/-- A lost kernel direction gives a positive lower bound uniform on the
half-to-one interval. Here s is the squared amplitude of the variation. -/
theorem window_growth (x : PureVector A) (hpure : W*Wᴴ = x.state.matrix)
    (hx : 0 ≤ X) (he : 0 ≤ Y) (hw : X*W = 0) (hne : Y*W ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ r : ℝ, 1/2 ≤ r →
      c * (s * |Real.log s|) ≤
        (g (X+r • Y+s • (W*Wᴴ)) - g (X+r • Y)) - (g (X+s • (W*Wᴴ))-g X) := by
  let H := X + (1/2:ℝ) • Y
  have hh : 0 ≤ H := add_nonneg hx (smul_nonneg (by norm_num : (0:ℝ) ≤ 1/2) he)
  have hn : H*W ≠ 0 := by
    unfold H
    rw [Matrix.add_mul,hw,zero_add,Matrix.smul_mul]
    exact smul_ne_zero (by norm_num : (1/2:ℝ) ≠ 0) hne
  let d := trPair (W*Wᴴ) (kerPart H) - trPair (W*Wᴴ) (kerPart X)
  have hd : d < 0 := by
    unfold d
    rw [(ker_pair_eq (nonneg_iff_posSemidef.mp hx).isHermitian W).mpr hw]
    exact sub_neg.mpr (ker_pair_lt (nonneg_iff_posSemidef.mp hh).isHermitian hn)
  obtain ⟨δ,h₀,hδ,hg⟩ := window_gap hx he
  have lim := (schur_coefficient hh x h₀ hδ (hg (1/2) le_rfl).2).sub
    (rank_one_coefficient hx x)
  simp only [← hpure] at lim
  refine ⟨-(d/2), by linarith only [hd], ?_⟩
  have hl := lim.eventually (gt_mem_nhds (show d < d/2 by linarith only [hd]))
  filter_upwards [self_mem_nhdsWithin,hl,Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot 0)] with s hs hl' hs'
  intro r hr
  have hp : 0 < s := hs
  have hq : Real.log s < 0 := hs'
  have hsm := g_increment hh (show H ≤ X+r • Y from add_le_add le_rfl
    (smul_le_smul_of_nonneg_right hr he)) (smul_nonneg hp.le
      (posSemidef_self_mul_conjTranspose W).nonneg)
  refine le_trans ?_ (sub_le_sub hsm (le_refl _))
  rw [← sub_div] at hl'
  rw [abs_of_neg hq,mul_neg,neg_mul_neg]
  exact ((div_lt_iff_of_neg (mul_neg_of_pos_of_neg hp hq)).mp hl').le

end StrongAdditivity.IntegralProbe
