import StrongAdditivity.GainExpansion
import StrongAdditivity.ScoreContinuous

/-! # Integrating the actual two-copy finite difference -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F]

open MeasureTheory

def copyScale (t : ℝ) := Real.exp (t/2)

theorem copyScale_pos (t : ℝ) : 0 < copyScale t := Real.exp_pos _

theorem copyScale_sq (t : ℝ) : copyScale t ^ 2 = Real.exp t := by
  rw [copyScale,sq,← Real.exp_add,add_halves]

theorem continuous_copyScale : Continuous copyScale :=
  Real.continuous_exp.comp (continuous_id.div_const _)

omit [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F] in
theorem continuous_trialTuple (Y Z : I → Matrix D F ℂ) (h : ℝ) :
    Continuous fun t => trialTuple Y Z (copyScale t) h := by
  refine continuous_pi fun i => continuous_matrix fun x y => ?_
  cases x <;> cases y <;> simp only [trialTuple,twoCopy,fromBlocks_apply₁₁,
    fromBlocks_apply₁₂,fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.smul_apply]
  all_goals first | exact continuous_const | exact continuous_copyScale.smul continuous_const

namespace GainMap
variable (S : GainMap I) (Y Z : I → Matrix D F ℂ)

def flux (h t : ℝ) := (S.value (trialTuple Y Z (copyScale t) h) -
    (1+Real.exp t) * S.value Y) / h^2

def area (h R : ℝ) := ∫ t in (-R)..R, S.flux Y Z h t

omit [DecidableEq F] in
theorem continuous_value : Continuous (S.value (D := D) (F := F)) :=
  (continuous_G.comp (continuous_combine S.K)).sub
    (continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_G.comp (continuous_apply i)))

omit [DecidableEq F] in
theorem continuous_flux (h : ℝ) : Continuous (S.flux Y Z h) :=
  ((S.continuous_value.comp (continuous_trialTuple Y Z h)).sub
    ((continuous_const.add Real.continuous_exp).mul continuous_const)).div_const _

variable {S Y Z} {r t h η : ℝ}
theorem flux_profile (hg : S.Relative Y Z r) (hh : 0 < h) (hη : 0 < η) (hη' : η ≤ 1/6)
    (hs : h^2 * r ≤ η^2 * Real.exp t) :
    |S.flux Y Z h t - S.profile Y Z t| ≤
      56 * η^3 * (1+Real.exp t) * tupleMass Y / h^2 := by
  rw [← copyScale_sq t] at hs
  have ha := S.expansion hg (copyScale_pos t) hη hη' hs
  rw [copyScale_sq,Real.log_exp] at ha
  rw [flux,div_sub' (pow_pos hh 2).ne',abs_div,abs_of_pos (pow_pos hh _)]
  exact div_le_div_of_nonneg_right ha (sq_nonneg _)

theorem area_comparison {D' : I → Matrix D F ℂ} {R L : ℝ}
    (hR : 0 ≤ R) (hf : ∀ t, |t| ≤ R → |S.flux Y D' h t - S.profile Y Z t| ≤ L) :
    |S.area Y D' h R - ∫ t in (-R)..R, S.profile Y Z t| ≤ L * (2*R) := by
  rw [area,← intervalIntegral.integral_sub ((S.continuous_flux Y D' h).intervalIntegrable _ _)
    ((S.profile_continuous Y Z).intervalIntegrable _ _),← Real.norm_eq_abs,
    show 2*R = |R - -R| by rw [sub_neg_eq_add,abs_of_nonneg (by linarith),two_mul]]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Real.norm_eq_abs]
  apply hf
  rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at ht
  exact abs_le.mpr ⟨ht.1.le,ht.2⟩

end GainMap
end StrongAdditivity
