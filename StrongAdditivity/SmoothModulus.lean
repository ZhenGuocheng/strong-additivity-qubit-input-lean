import StrongAdditivity.LevelBudget
import StrongAdditivity.SignScore
import StrongAdditivity.FitErrors
import StrongAdditivity.WeightedGains

/-! # A dimension-independent Lipschitz modulus for the regularized functional -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} (o : Ordering u)
    {K : I → Matrix B E ℂ} {C : CMatrix I} {a p : ℝ} (h : CycleData u K C a)
    {A : Type} [Fintype A] [DecidableEq A]
    {Y W : I → CMatrix A}

/-- The objective after cutoff, averaging the signs and adjusting the cost. -/
def smoothObjective (c p : ℝ) (Y : I → CMatrix A) :=
  value (smoothed o h.regular.orthogonal p) Y - (blockCost (adjustedCost o C c p) Y).re

def slopeBound (o : Ordering u) (B : Type) [Fintype B] (C : CMatrix I) (c : ℝ) :=
  massCeiling o * (8 * variationFactor I B) + chargeBound o C c * 5

omit [DecidableEq B] in
theorem slopeBound_nonneg (c : ℝ) : 0 ≤ slopeBound o B C c := by
  have h₁ := massCeiling_pos o
  have h₂ := variationFactor_nonneg I B
  have h₃ : 0 ≤ chargeBound o C c := by
    unfold chargeBound
    have := costSize_nonneg C
    have := u.pos
    positivity
  unfold slopeBound
  positivity

variable [Nonempty I]

theorem smooth_lip_pos (ha : a ≤ 1/2) (c : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (hy : 0 < tupleMass Y) (hm : tupleMass Y ≤ 2) (hw : tupleMass (W-Y) ≤ 1) :
    p^2 * |smoothObjective o h c p W - smoothObjective o h c p Y| ≤
      slopeBound o B C c * √(tupleMass (W-Y)) := by
  have h₁ := smoothed_change o h ha hp hp' hy hm hw
  have h₂ := adjusted_change o c hp h.herm hm hw
  have h₃ := mass_ceiling o h.regular.orthogonal hp hp'
  have hv := variationFactor_nonneg I B
  unfold Change at h₁
  have h₄ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans h₃)
    (by positivity : 0 ≤ 8 * variationFactor I B * √(tupleMass (W-Y)))
  have h₅ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg p)
  have h₆ := mul_le_mul_of_nonneg_right (pow_le_one₀ hp.le hp' (n := 2))
    (abs_nonneg ((blockCost (adjustedCost o C c p) W).re - (blockCost (adjustedCost o C c p) Y).re))
  unfold smoothObjective slopeBound
  rw [sub_sub_sub_comm]
  refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (sq_nonneg p)).trans ?_
  linarith only [h₂,h₄,h₅,h₆]

theorem smooth_lip (ha : a ≤ 1/2) (c : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (hy : tupleMass Y ≤ 2) (hw : tupleMass W ≤ 2) (hd : tupleMass (W-Y) ≤ 1) :
    p^2 * |smoothObjective o h c p W - smoothObjective o h c p Y| ≤
      slopeBound o B C c * √(tupleMass (W-Y)) := by
  rcases (tupleMass_nonneg Y).eq_or_lt with h₁|h₁
  · rcases (tupleMass_nonneg W).eq_or_lt with h₂|h₂
    · rw [tupleMass_zero h₁.symm,tupleMass_zero h₂.symm,sub_self,abs_zero,mul_zero,
        sub_self,tupleMass_zero_blocks,Real.sqrt_zero,mul_zero]
    rw [abs_sub_comm,mass_sub_symm]
    exact smooth_lip_pos o h ha c hp hp' h₂ hw ((mass_sub_symm Y W).trans_le hd)
  exact smooth_lip_pos o h ha c hp hp' h₁ hy hd

end StrongAdditivity.IntegralProbe
