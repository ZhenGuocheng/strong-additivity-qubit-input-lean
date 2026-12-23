import StrongAdditivity.VariationLevel

/-! # Choosing the actual cutoff without rounding the logarithmic scale -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {s : DecayScale}

def floorError (s : DecayScale) (j : ℕ) := Real.exp (-√((s.x j)⁻¹))

theorem real_level (e : ℕ → ℝ) (hf : s.Fast e) (hl : ∀ j, floorError s j ≤ e j) :
    ∃ d : Level s, (∀ᶠ j in atTop, cutoff (d.rate j) = e j) ∧
      ∀ j, |Real.log (cutoff (d.rate j))| ≤ √((s.x j)⁻¹) := by
  let f := fun j => min 1 (e j)
  let p := fun j => f j ^ (1/128:ℝ)
  have he (j) : floorError s j ≤ f j :=
    le_min (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))) (hl j)
  have hx (j) : 0 < f j := (Real.exp_pos _).trans_le (he j)
  have hu (j) : f j ≤ 1 := min_le_left _ _
  have hp (j) : 0 < p j := Real.rpow_pos_of_pos (hx j) _
  have hb (j) : p j ≤ 1 :=
    Real.rpow_le_one (hx j).le (hu j) (by norm_num)
  have hq (j) : p j ^ 128 = f j := by
    unfold p
    rw [← Real.rpow_mul_natCast (hx j).le,
      show (1/128:ℝ) * (128:ℕ) = 1 by norm_num,Real.rpow_one]
  have hs : s.Fast p := by
    intro n
    filter_upwards [hf (n*128)] with j hj
    rw [abs_of_pos (hp j)]
    apply le_of_not_gt
    intro hg
    have := pow_lt_pow_left₀ hg (pow_nonneg (s.pos j).le _) (by decide : 128 ≠ 0)
    rw [hq,← pow_mul] at this
    exact this.not_ge ((min_le_right _ _).trans ((le_abs_self _).trans hj))
  have ha (j) : |Real.log (cutoff (p j))| ≤ √((s.x j)⁻¹) := by
    rw [cutoff,hq,abs_of_nonpos (Real.log_nonpos (hx j).le (hu j))]
    have hh := Real.log_le_log (Real.exp_pos _) (he j)
    rw [Real.log_exp] at hh
    linarith only [hh]
  have hm : s.Moderate (fun j => window (p j)) := by
    apply (DecayScale.Moderate.inv_scale s).sqrt.of_bound
    refine Eventually.of_forall fun j => ?_
    have hj := ha j
    rw [cutoff,Real.log_pow] at hj
    rw [abs_of_nonneg (window_nonneg (hp j) (hb j)),window]
    push_cast at hj
    linarith [(abs_le.mp hj).1,Real.sqrt_nonneg ((s.x j)⁻¹)]
  refine ⟨⟨p,hp,hb,hs,hm⟩,?_,ha⟩
  filter_upwards [hf 0] with j hj
  rw [pow_zero] at hj
  exact (hq j).trans (min_eq_right ((le_abs_self _).trans hj))

end StrongAdditivity.IntegralProbe
