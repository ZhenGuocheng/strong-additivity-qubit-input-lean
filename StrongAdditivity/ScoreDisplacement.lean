import StrongAdditivity.CostBudget
import StrongAdditivity.GainBound

/-! # The change of the objective under a small displacement of the tuple -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B E D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {K : I → Matrix B E ℂ} {C : CMatrix I} {Y W : I → Matrix D F ℂ}

def objectiveFactor (B : Type) [Fintype B] (C : CMatrix I) :=
  8 * holderFactor I B + 5 * costSize C

omit [DecidableEq B] [DecidableEq I] in
theorem objectiveFactor_nonneg (B : Type) [Fintype B] (C : CMatrix I) :
    0 ≤ objectiveFactor B C := by
  unfold objectiveFactor
  have h₁ := holderFactor_nonneg I B
  have h₂ := costSize_nonneg C
  positivity

omit [DecidableEq I] [DecidableEq D] [DecidableEq F] in
theorem nonempty_of_mass (h : 0 < tupleMass Y) : Nonempty D := by
  by_contra! hd
  simp [tupleMass_eq,show ∀ i, Y i = 0 from fun _ => Subsingleton.elim _ _] at h

theorem objective_change [Nonempty I] (hk : OrthogonalMap K (fun _ => 1))
    (hc : C.IsHermitian) (hy : 0 < tupleMass Y) (hm : tupleMass Y ≤ 2)
    (hw : tupleMass (W-Y) ≤ 1) :
    |J₀ K C W - J₀ K C Y| ≤ objectiveFactor B C * √(tupleMass (W-Y)) := by
  have h₀ := nonempty_of_mass hy
  have ha := blockGain_bound hk (fun _ => le_rfl) Y (W-Y)
  have hb := cost_change hc Y (W-Y)
  rw [add_sub_cancel] at ha hb
  have hu : √(tupleMass Y + tupleMass (W-Y) + 1) ≤ 2 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  have hv : 2*√(tupleMass Y) + √(tupleMass (W-Y)) ≤ 5 := by
    have h₁ : √(tupleMass Y) ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    have h₂ : √(tupleMass (W-Y)) ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
    linarith
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) (holderFactor_nonneg I B))) (Real.sqrt_nonneg (tupleMass (W-Y)))
  have h₂ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (costSize_nonneg C))
    (Real.sqrt_nonneg (tupleMass (W-Y)))
  have h₃ := add_le_add (ha.trans h₁) (hb.trans h₂)
  simp only [blockGain, one_mul] at h₃
  rw [J₀,J₀,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (h₃.trans_eq (by unfold objectiveFactor; ring))

namespace Regulation

theorem score_loss [Nonempty I] (u : Regulation I) (hk : OrthogonalMap K (fun _ => 1))
    (hc : C.IsHermitian) (hy : 0 < tupleMass Y) (hm : tupleMass Y ≤ 2)
    (hw : tupleMass (W-Y) ≤ 1) {N : ℕ} (h : u.penalty N Y ≤ u.penalty N W) :
    u.score K C N Y - u.score K C N W ≤ objectiveFactor B C * √(tupleMass (W-Y)) := by
  have h₁ := (abs_le.mp (objective_change hk hc hy hm hw)).1
  rw [score,score]
  linarith only [h₁,mul_le_mul_of_nonneg_left h u.pos.le]

end Regulation
end StrongAdditivity
