import StrongAdditivity.ComparisonErrors
import StrongAdditivity.AreaEstimate

/-! # The integrated finite difference and its common-direction model -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I] {A : ℕ → Type}
  [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] {s : DecayScale} {p c : ℕ → ℝ}
  {S : ℕ → GainMap I} {Y D T Z : (j : ℕ) → I → CMatrix (A j)}

namespace Comparison
variable (h : Comparison s p c S Y D T Z) [Nonempty I] [∀ j, Nonempty (A j)]
include h

theorem mJump : s.Moderate (fun j => HS ((S j).jump (Y j) (D j) (T j))) := by
  simpa only [sub_sub_cancel] using h.mResidual.hs_sub
    (h.nResidual.fast (h.fast.moderate.pow 2) (fun j => pow_pos (h.pos j) 2)).moderate

theorem nModel :
    s.Negligible (fun j => p j ^ 2) (fun j => (S j).integratedTerm (Y j) (Z j) (StrongAdditivity.window (p j)) -
      (S j).model (Y j) (D j) (T j) (StrongAdditivity.window (p j))) := by
  have hm : s.Moderate (fun j => HS (combine (S j).K (D j))) :=
    h.mD.sqrt.of_bound (Eventually.of_forall fun j =>
      (abs_of_nonneg (HS_nonneg _)).trans_le ((S j).orthogonal.HS_le (S j).bounded _))
  have hn : s.Moderate (fun j => HS (combine (S j).K (omegaBlocks (Y j) (D j)))) :=
    h.mOmega.sqrt.of_bound (Eventually.of_forall fun j =>
      (abs_of_nonneg (HS_nonneg _)).trans_le ((S j).orthogonal.HS_le (S j).bounded _))
  have h₁ := (h.nResidual.replace_mass (h.fast.moderate.pow 2) (fun j => pow_pos (h.pos j) 2) h.mJump).mul
    (DecayScale.Moderate.const s (2:ℝ)⁻¹)
  have h₂ := h.nOmega.replace_ip h.nResidual hn h.mResidual
  have h₃ := h.window.mul_negligible (h.nZ.replace_ip h.nResidual hm h.mResidual)
  have h₄ := ((DecayScale.Moderate.const s 2).mul h.window).mul_negligible
    (h.nZ.replace_ip h.nRight hm (h.nRight.moderate_of_sub (h.fast.moderate.pow 2) (fun j => pow_pos (h.pos j) 2) h.right))
  apply (((h₁.add h₂).add h₃).add h₄).mono
  refine Eventually.of_forall fun j => ?_
  unfold GainMap.integratedTerm GainMap.model
  exact le_of_eq (congrArg abs (by ring))

theorem nArea :
    s.Negligible (fun j => p j ^ 2) (fun j => (S j).area (Y j) (D j) (p j ^ 24) (StrongAdditivity.window (p j)) -
      (S j).integratedTerm (Y j) (Z j) (StrongAdditivity.window (p j))) := by
  have h₁ := (((DecayScale.Moderate.const s 12).mul h.factor).add
    ((DecayScale.Moderate.const s 112).mul h.mY)).mul_negligible
      (DecayScale.Negligible.power_sq h.fast (by decide : 3 ≤ 6))
  have h₂ := (((DecayScale.Moderate.const s 48).mul_negligible
    (DecayScale.Negligible.power_sq h.fast (by decide : 3 ≤ 3))).mul h.reg).mul h.mY
  have hp (j : ℕ) : 0 < p j ^ 2 := pow_pos (h.pos j) 2
  have ht : ∀ᶠ j in atTop, p j ^ 20 ≤ 1/6 :=
    ((h.fast.pow (by decide : 0 < 20)).tendsto.eventually
      (gt_mem_nhds (by norm_num : (0:ℝ) < 1/6))).mono fun _ he => le_of_lt he
  apply ((h₁.mul ((DecayScale.Moderate.const s 2).mul h.window)).add h₂).of_bound
  have hs := h.fast.pow (by decide : 0 < 2)
  filter_upwards [h.close,ht,h.reg.le_inv_fast hs hp,h.mZ.le_inv_fast hs hp] with j hj ht' hc hz
  apply GainMap.area_estimate (h.pos j) (h.small j) ht' (h.fit j).selected (h.reg_pos j)
    hc (h.size j) hz
  rw [mass_sub_symm]
  exact (h.fit j).distD.trans hj

theorem weighted_error_sq :
    s.Negligible (fun j => p j ^ 2) (fun j => (S j).area (Y j) (D j) (p j ^ 24) (StrongAdditivity.window (p j)) -
      (S j).model (Y j) (D j) (T j) (StrongAdditivity.window (p j))) := by
  simpa only [sub_add_sub_cancel] using h.nArea.add h.nModel

theorem weighted_error :
    s.Negligible p (fun j => (S j).area (Y j) (D j) (p j ^ 24) (StrongAdditivity.window (p j)) -
      (S j).model (Y j) (D j) (T j) (StrongAdditivity.window (p j))) := by
  have ht := h.weighted_error_sq
  unfold DecayScale.Negligible at ht ⊢
  apply (ht.mul_mod h.fast.moderate).mono
  refine Eventually.of_forall fun j => ?_
  apply le_of_eq
  congr 1
  have hp := h.pos j
  field_simp

end Comparison
end StrongAdditivity
