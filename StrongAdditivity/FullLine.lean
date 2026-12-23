import StrongAdditivity.TestLine
import StrongAdditivity.VariationLevel

/-! # The first variation at the square root of the cutoff -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    (v : w.Probe) (d : Level w.scale)

def fullLine : w.Tuples := fun j =>
  direction (v.N j) (v.W j) (v.Q j) (v.D j) (fullWindow (d.rate j))

omit [DecidableEq I] in
theorem moderate_line : w.scale.Moderate (fun j => tupleMass (fullLine v d j)) := by
  exact moderate_plus (moderate_plus (v.mFromRow v.mQ)
    (moderate_scale (DecayScale.Moderate.const w.scale (-1)) (v.mFromCol v.mQ)))
    (moderate_scale (moderate_fullWindow d.moderate_window).neg (moderate_plus (v.mFromCol v.mD) (v.mFromRow v.mD)))

def fullRemainder (j : ℕ) (S : GainMap I) :=
  (S.value (stepBlocks (w j).Y (fullLine v d j) (d.rate j ^ 64)) - S.value (w j).Y) /
      (d.rate j ^ 64) - S.vel (w j).Y (fullLine v d j)

variable [Nonempty I] {S : ℕ → GainMap I}

theorem full_line_error (hs : ∀ j, (S j).factor ≤ variationFactor I B) :
    w.scale.Negligible (fun j => d.rate j ^ 2) (fun j => fullRemainder v d j (S j)) := by
  apply ((w.moderate_error (moderate_line v d)).mul_negligible
    (DecayScale.Negligible.power_sq d.fast_rate (by decide : 3 ≤ 32))).of_bound
  refine Eventually.of_forall fun j => ?_
  let _ : Nonempty (w j).A := nonempty_of_mass
    (by linarith [(w j).lower] : 0 < tupleMass (w j).Y)
  have hp := d.pos j
  have hh := (S j).taylor (w j).Y (fullLine v d j) (pow_nonneg hp.le 64)
    (pow_le_one₀ hp.le (d.small j))
  have he : √(d.rate j ^ 64) = d.rate j ^ 32 := by
    rw [show 64 = 32*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
  rw [he] at hh
  rw [fullRemainder,div_sub' (pow_pos hp 64).ne',abs_div,abs_of_pos (pow_pos hp 64),
    div_le_iff₀ (pow_pos hp 64)]
  apply hh.trans
  unfold gainError
  convert mul_le_mul_of_nonneg_right (hs j)
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hp.le 64)
      (by norm_num : (0:ℝ) ≤ 2)) (Real.sqrt_nonneg _)) (pow_nonneg hp.le 32)) (Real.sqrt_nonneg _) :
      0 ≤ d.rate j ^ 64 * 2 * √(tupleMass (w j).Y + tupleMass (fullLine v d j) + 1) *
      d.rate j ^ 32 * √(tupleMass (fullLine v d j))) using 1 <;> ring


def fullTrial {A : Type} [Fintype A] [DecidableEq A] (Y N W : I → CMatrix A) (p z : ℝ) : Trial I A :=
  let D := act N Y
  ⟨Y,D,direction N W (omegaBlocks Y D) D (fullWindow p),p^32,p^64,fullWindow p,z⟩

variable {A : Type} [Fintype A] [DecidableEq A] {Y N W : I → CMatrix A} {r : ℝ}

omit [Nonempty I] in
theorem full_identity (ha : Actions u Y N W r) {S : GainMap I}
    (hr : RowSupport u.row S.K) (hc : RowSupport u.col (adjBlocks S.K)) (p z : ℝ) :
    let T := fullTrial Y N W p z
    let D := act N Y
    let E := revAct W Y
    T.test S - z - hsSq (S.jump Y D E) =
      2 * (S.area Y D T.h T.R - S.model Y D E T.R) +
      ((S.value (stepBlocks Y T.Z T.k) - S.value Y) / T.k - S.vel Y T.Z) := by
  dsimp only
  have hm := gain_direction ha hr hc (fullWindow p)
  dsimp only at hm
  simp only [Trial.test,fullTrial]
  linarith only [hm]

def smoothTrial (j : ℕ) (z : ℝ) := fullTrial (w j).Y (v.N j) (v.W j) (d.rate j) z

end StrongAdditivity.IntegralProbe
