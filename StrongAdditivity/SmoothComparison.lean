import StrongAdditivity.ComparisonFormula
import StrongAdditivity.CutoffProfile
import StrongAdditivity.DualJump
import StrongAdditivity.RelativeReplacement

/-! # Replacing the small difference of directions under the logarithms -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter Topology IntegralProbe

variable {I : Type} [Fintype I] [DecidableEq I] {A : ℕ → Type}
  [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] {s : DecayScale} {c : ℕ → ℝ}
  {S : ℕ → GainMap I} {Y D T Z : (j : ℕ) → I → CMatrix (A j)}

namespace Comparison
variable {d : Level s} (h : Comparison s (d.auxiliary (Fintype.card I)) c S Y D T Z)
variable (hg : ∀ j, RelativeGram (combine (S j).K (Y j)) (combine (S j).K (D j))
    (c j / d.rate j ^ 128))
variable (hc : ∀ᶠ j in atTop, √(tupleMass (D j - T j)) ≤
      √(Fintype.card I : ℝ) * d.rate j ^ 128)
include h

theorem smooth_model (hj : JumpControl d S Y D T) :
    s.Negligible (fun j => d.rate j ^ 2) (fun j => (S j).integratedTerm (Y j) (D j) (fullWindow (d.rate j)) -
      (S j).model (Y j) (D j) (T j) (fullWindow (d.rate j))) := by
  have hm : s.Moderate (fun j => HS (combine (S j).K (D j))) :=
    h.mD.sqrt.of_bound (Eventually.of_forall fun j =>
      (abs_of_nonneg (HS_nonneg _)).trans_le ((S j).orthogonal.HS_le (S j).bounded _))
  have hn : s.Moderate (fun j => HS (combine (S j).K (omegaBlocks (Y j) (D j)))) :=
    h.mOmega.sqrt.of_bound (Eventually.of_forall fun j =>
      (abs_of_nonneg (HS_nonneg _)).trans_le ((S j).orthogonal.HS_le (S j).bounded _))
  have hx := hj.replace
  have h₁ := (hx.replace_mass (d.fast_rate.moderate.pow 2) (fun j => pow_pos (d.pos j) 2) hj.bounded).mul
    (DecayScale.Moderate.const s (2:ℝ)⁻¹)
  have h₂ := hn.mul_negligible hx
  have h₃ := (moderate_fullWindow d.moderate_window).mul_negligible (hm.mul_negligible hx)
  have h₄ : s.Negligible (fun j => d.rate j ^ 2) (fun j =>
      |(hsSq ((S j).residual (Y j) (D j)) - hsSq ((S j).jump (Y j) (D j) (T j))) * (2:ℝ)⁻¹|) :=
    h₁.mono (Eventually.of_forall fun _ => (abs_abs _).le)
  apply ((h₄.add h₂).add h₃).of_bound
  refine Eventually.of_forall fun j => ?_
  let U := (S j).residual (Y j) (D j)
  let V := (S j).jump (Y j) (D j) (T j)
  let W := combine (S j).K (D j)
  let Q := combine (S j).K (omegaBlocks (Y j) (D j))
  let R := fullWindow (d.rate j)
  have hr : 0 ≤ R := fullWindow_nonneg (d.pos j) (d.small j)
  have he := ip_bound W (U-V)
  rw [ip_sub] at he
  have hf := ip_bound Q (U-V)
  rw [ip_sub] at hf
  unfold GainMap.integratedTerm GainMap.model
  change |hsSq U / 2 + ip Q U + R * ip W U + _ -
    (hsSq V / 2 + ip Q V + R * ip W V + _)| ≤
    |(hsSq U - hsSq V) * (2:ℝ)⁻¹| + HS Q * HS (U-V) + R * (HS W * HS (U-V))
  rw [abs_le]
  have ht := abs_le.mp (le_refl |(hsSq U - hsSq V) * (2:ℝ)⁻¹|)
  constructor <;> linarith only [ht.1,ht.2,(abs_le.mp hf).1,(abs_le.mp hf).2,
    mul_le_mul_of_nonneg_left (abs_le.mp he).1 hr,mul_le_mul_of_nonneg_left (abs_le.mp he).2 hr]

include hg hc

theorem smooth_area :
    s.Negligible (fun j => d.rate j ^ 2) (fun j => (S j).area (Y j) (D j) (d.rate j ^ 32) (fullWindow (d.rate j)) -
      (S j).integratedTerm (Y j) (D j) (fullWindow (d.rate j))) := by
  have h₂ := DecayScale.Moderate.const s 2
  have h₁ := ((h₂.mul (h.reg.pow 2)).mul_negligible
    (DecayScale.Negligible.power_sq d.fast_rate (by decide : 3 ≤ 48))).mul
      (h₂.mul (moderate_fullWindow d.moderate_window))
  have h₄ := ((DecayScale.Moderate.const s 24).mul_negligible
    (DecayScale.Negligible.power_sq d.fast_rate (by decide : 3 ≤ 4))).mul
    ((DecayScale.Moderate.const s (2*(Fintype.card I : ℝ))).add ((DecayScale.Moderate.const s 28).mul h.reg))
  apply (h₁.add h₄).of_bound
  filter_upwards [hc] with j hj
  exact (h.fit j).cutoff_area (hg j) (h.reg_pos j) (d.pos j) (d.small j) (h.size j) hj

theorem smooth_error (hj : JumpControl d S Y D T) :
    s.Negligible (fun j => d.rate j ^ 2) (fun j => (S j).area (Y j) (D j) (d.rate j ^ 32) (fullWindow (d.rate j)) -
      (S j).model (Y j) (D j) (T j) (fullWindow (d.rate j))) := by
  simpa only [sub_add_sub_cancel] using (h.smooth_area hg hc).add (h.smooth_model hj)

end Comparison

end StrongAdditivity
