import StrongAdditivity.Comparison

/-! # Uniform replacement of the selected direction under the relative logarithm -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Filter Topology

variable {I : Type} [Fintype I] [DecidableEq I] {A : ℕ → Type}
  [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] {s : DecayScale} {p c : ℕ → ℝ}
  {S : ℕ → GainMap I} {Y D T Z : (j : ℕ) → I → CMatrix (A j)}

namespace GainMap

def jump {A : Type} [Fintype A] [DecidableEq A] (S : GainMap I) (Y D T : I → CMatrix A) :=
  S.leftLog Y T - S.rightLog Y D

def model {A : Type} [Fintype A] [DecidableEq A] (S : GainMap I) (Y D T : I → CMatrix A) (R : ℝ) :=
  hsSq (S.jump Y D T)/2 + ip (combine S.K (omegaBlocks Y D)) (S.jump Y D T) +
    R * ip (combine S.K D) (S.jump Y D T) + 2*R * ip (combine S.K D) (S.rightLog Y D)

end GainMap

theorem DecayScale.Negligible.power_four {r : ℕ → ℝ} (h : s.Fast r) {n : ℕ} (hn : 5 ≤ n) :
    s.Negligible (fun j => (r j ^ 2)^2) (fun j => r j ^ n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  unfold DecayScale.Negligible
  apply (h.pow (by omega : 0 < k+1)).mono
  refine Eventually.of_forall fun j => ?_
  by_cases he : r j = 0
  · simp [he]
  change |r j ^ (5+k) / (r j^2)^2| ≤ _
  rw [show 5+k = k+1+(2*2) by omega,pow_add,pow_mul,mul_div_cancel_right₀ _ (by positivity)]

namespace Comparison
variable (h : Comparison s p c S Y D T Z)
include h

theorem nZ : s.Negligible (fun j => p j ^ 2) (fun j => HS (combine (S j).K (Z j) - combine (S j).K (D j))) := by
  apply (DecayScale.Negligible.power_sq h.fast (by decide : 3 ≤ 128)).of_bound
  filter_upwards [h.close] with j hj
  rw [abs_of_nonneg (HS_nonneg _),← combine_sub]
  exact ((S j).orthogonal.HS_le (S j).bounded _).trans ((h.fit j).distD.trans hj)

theorem nOmega : s.Negligible (fun j => p j ^ 2) (fun j =>
    HS (combine (S j).K (omegaBlocks (Y j) (Z j)) - combine (S j).K (omegaBlocks (Y j) (D j)))) := by
  apply DecayScale.Negligible.of_square
  have hm := (DecayScale.Moderate.const s (Fintype.card I : ℝ)).add
    (((DecayScale.Moderate.const s 2).mul ((DecayScale.Moderate.const s 4).mul h.reg)).mul h.mY)
  apply (((DecayScale.Moderate.const s 4).mul_negligible
    (DecayScale.Negligible.power_four h.fast (by decide : 5 ≤ 128))).mul hm).of_bound
  filter_upwards [h.close] with j hj
  rw [abs_of_nonneg (sq_nonneg _),HS_sq,← combine_sub]
  exact ((S j).combined_mass_le _).trans (omega_change (h.fit j).selected.block (h.fit j).d
    (h.reg_pos j) (pow_pos (h.pos j) _) ((h.fit j).distD.trans hj))

variable [Nonempty I] [∀ j, Nonempty (A j)]

theorem nLeft : s.Negligible (fun j => p j ^ 2) (fun j => HS
    ((S j).leftLog (Y j) (Z j) - (S j).leftLog (Y j) (T j))) := by
  apply ((h.mCenter h.dimB).mul_negligible
    (DecayScale.Negligible.power_sq h.fast (by decide : 3 ≤ 64))).of_bound
  filter_upwards [h.close] with j hj
  rw [abs_of_nonneg (HS_nonneg _)]
  apply ((h.fit j).left_change (h.reg_pos j).le (pow_pos (h.pos j) 128)
    (pow_le_one₀ (h.pos j).le (h.small j)) hj).trans_eq
  rw [show (128:ℕ) = 64*2 by decide,pow_mul,Real.sqrt_sq (pow_nonneg (h.pos j).le _)]

theorem nRight : s.Negligible (fun j => p j ^ 2) (fun j => HS
    ((S j).rightLog (Y j) (Z j) - (S j).rightLog (Y j) (D j))) := by
  apply ((h.mCenter h.dimE).mul_negligible
    (DecayScale.Negligible.power_sq h.fast (by decide : 3 ≤ 64))).of_bound
  filter_upwards [h.close] with j hj
  rw [abs_of_nonneg (HS_nonneg _)]
  apply ((h.fit j).right_change (h.reg_pos j).le (pow_pos (h.pos j) 128)
    (pow_le_one₀ (h.pos j).le (h.small j)) hj).trans_eq
  rw [show (128:ℕ) = 64*2 by decide,pow_mul,Real.sqrt_sq (pow_nonneg (h.pos j).le _)]

theorem nResidual : s.Negligible (fun j => p j ^ 2) (fun j => HS
    ((S j).residual (Y j) (Z j) - (S j).jump (Y j) (D j) (T j))) := by
  apply (h.nLeft.hs_sub h.nRight).mono
  refine Eventually.of_forall fun j => ?_
  rw [GainMap.residual_eq,GainMap.jump,sub_sub_sub_comm]

end Comparison
end StrongAdditivity
