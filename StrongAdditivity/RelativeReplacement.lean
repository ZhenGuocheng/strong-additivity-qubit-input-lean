import StrongAdditivity.SharedColumn
import StrongAdditivity.LogFactor
import StrongAdditivity.ComparisonErrors

/-! # Using the relative bounds on the complete action difference -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
open IntegralProbe RelativeLog

variable {I : Type} [Fintype I] [DecidableEq I] {A : ℕ → Type}
  [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)] {s : DecayScale} {c : ℕ → ℝ}
  {S : ℕ → GainMap I} {Y D T Z : (j : ℕ) → I → CMatrix (A j)}

structure JumpControl (d : Level s) (S : ℕ → GainMap I) (Y D T : (j : ℕ) → I → CMatrix (A j)) : Prop where
  bounded : s.Moderate (fun j => HS ((S j).jump (Y j) (D j) (T j)))
  replace : s.Negligible (fun j => d.rate j ^ 2) (fun j =>
    HS ((S j).residual (Y j) (D j) - (S j).jump (Y j) (D j) (T j)))

set_option maxHeartbeats 680000 in
theorem Comparison.relative_jump [Nonempty I] {d : Level s}
    (h : Comparison s (d.auxiliary (Fintype.card I)) c S Y D T Z)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    {m m' : Matching I} {δ : ℕ → ℝ} (hδ : ∀ j, 0 < δ j)
    (hf : ∀ j, GramFloor (δ j) (Y j))
    (hm : ∀ j, ComparableGrams m.mate m'.mate (s.x j) (Y j))
    (hr : ∀ j, RowSupport m (S j).K) (hr' : ∀ j, RowSupport m' (adjBlocks (S j).K))
    (hg : ∀ j, GramControl (S j).K (a*cutoff (d.rate j)))
    (hg' : ∀ j, GramControl (adjBlocks (S j).K) (a/4*cutoff (d.rate j)))
    (hc : ∀ᶠ j in atTop, √(tupleMass (D j - T j)) ≤
      √(Fintype.card I : ℝ) * d.rate j ^ 128) : JumpControl d S Y D T := by
  have hp (j : ℕ) := ((Matrix.PosDef.one : (1 : CMatrix (A j)).PosDef).smul
    (hδ j)).isStrictlyPositive
  have hl (j : ℕ) (U : I → CMatrix (A j)) := row_log (Y := Y j) (m := m) (S j) (hg j)
    (mul_pos ha (cutoff_pos (d.pos j))) ((mul_le_of_le_one_right ha.le (cutoff_small (d.pos j) (d.small j))).trans ha')
    (fun i => Matrix.isStrictlyPositive_iff_posDef.mp ((hp j).of_le (hf j i).1))
    (s.pos j) (s.small j) (hm j).1 (hr j) U
  have hr₀ (j : ℕ) := col_log (Y := Y j) (m := m') (S j) (hg' j)
    (mul_pos (by positivity) (cutoff_pos (d.pos j)))
    ((mul_le_of_le_one_right (by positivity) (cutoff_small (d.pos j) (d.small j))).trans (by linarith))
    (fun i => Matrix.isStrictlyPositive_iff_posDef.mp ((hp j).of_le (hf j i).2))
    (s.pos j) (s.small j) (hm j).2 (hr' j) (D j)
  have ml := moderate_factor I d ha h.dimB
  have mr := moderate_factor I d (show 0 < a/4 by positivity) h.dimE
  have mt : s.Moderate (fun j => tupleMass (T j)) :=
    (h.reg.mul h.mY).of_bound (Eventually.of_forall fun j =>
      (abs_of_nonneg (tupleMass_nonneg _)).trans_le (relative_mass (h.fit j).t))
  constructor
  · have ht : s.Moderate (fun j => HS ((S j).leftLog (Y j) (T j))) :=
      (ml.mul mt.sqrt).of_bound (Eventually.of_forall fun j =>
        (abs_of_nonneg (HS_nonneg _)).trans_le (hl j (T j)))
    have hd : s.Moderate (fun j => HS ((S j).rightLog (Y j) (D j))) :=
      (mr.mul h.mD.sqrt).of_bound (Eventually.of_forall fun j =>
        (abs_of_nonneg (HS_nonneg _)).trans_le (hr₀ j))
    exact ht.hs_sub hd
  have hn : s.Negligible (fun j => d.rate j ^ 2) (fun j => √(tupleMass (D j - T j))) := by
    apply ((DecayScale.Moderate.const s (√(Fintype.card I : ℝ))).mul_negligible
      (DecayScale.Negligible.power_sq d.fast_rate (by decide : 3 ≤ 128))).of_bound
    filter_upwards [hc] with j hj
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (ml.mul_negligible hn).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (HS_nonneg _),GainMap.residual_eq,GainMap.jump,sub_sub_sub_comm,sub_self,sub_zero,
    ← GainMap.leftLog_sub]
  exact hl j _

end StrongAdditivity
