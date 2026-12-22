import StrongAdditivity.TestBudget
import StrongAdditivity.TestDirection

/-! # Control of the first-order direction and its remainder -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    (v : w.Probe) (d : w.Cut)

def line : w.Tuples := fun j =>
  direction (v.N j) (v.W j) (v.Q j) (v.D j) (window (d.rate j))

omit [DecidableEq I] in
theorem mLine : w.scale.Moderate (fun j => tupleMass (line v d j)) := by
  exact moderate_plus (moderate_plus (v.mFromRow v.mQ)
    (moderate_scale (DecayScale.Moderate.const w.scale (-1)) (v.mFromCol v.mQ)))
    (moderate_scale d.moderate_window.neg (moderate_plus (v.mFromCol v.mD) (v.mFromRow v.mD)))

def remainder (j : ℕ) (S : GainMap I) :=
  (S.value (stepBlocks (w j).Y (line v d j) (d.rate j ^ 24)) - S.value (w j).Y) /
      (d.rate j ^ 24) - S.vel (w j).Y (line v d j)

variable [Nonempty I] {S : ℕ → GainMap I}

theorem line_error (hs : ∀ j, (S j).factor ≤ variationFactor I B) :
    w.scale.Negligible (fun j => d.rate j ^ 2) (fun j => remainder v d j (S j)) := by
  apply ((w.moderate_error (mLine v d)).mul_negligible
    (DecayScale.Negligible.power_sq d.fast_rate (by decide : 3 ≤ 12))).of_bound
  refine Eventually.of_forall fun j => ?_
  let _ : Nonempty (w j).A := nonempty_of_mass
    (by linarith [(w j).lower] : 0 < tupleMass (w j).Y)
  have hp := d.pos j
  have hh := (S j).taylor (w j).Y (line v d j) (pow_nonneg hp.le 24)
    (pow_le_one₀ hp.le (d.small j))
  have he : √(d.rate j ^ 24) = d.rate j ^ 12 := by
    rw [show 24 = 12*2 by decide,pow_mul,Real.sqrt_sq (by positivity)]
  rw [he] at hh
  rw [remainder,div_sub' (pow_pos hp 24).ne',abs_div,abs_of_pos (pow_pos hp 24),
    div_le_iff₀ (pow_pos hp 24)]
  apply hh.trans
  unfold gainError
  convert mul_le_mul_of_nonneg_right (hs j)
    (by positivity : 0 ≤ d.rate j ^ 24 * 2 * √(tupleMass (w j).Y + tupleMass (line v d j) + 1) *
      d.rate j ^ 12 * √(tupleMass (line v d j))) using 1 <;> ring

end StrongAdditivity.IntegralProbe
