import StrongAdditivity.TestSlack

/-! # The nonnegative test controls both versions of the residual -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    (v : w.Probe) (d : w.Cut)

def Controls (a : ℝ) (j : ℕ) (T : Trial I (w j).A) : Prop :=
  ∀ (S : GainMap I) (b : Bool), Admissible u B E a S b →
    square v j S ≤ T.test S ∧
    hsSq (S.residual (w j).Y (if b then v.D j else v.T j)) ≤ T.test S

variable {v d} {a : ℝ} {z : ℕ → ℝ}

theorem Slack.control (h : Slack v d a z) :
    ∀ᶠ j in atTop, Controls v a j (trial v d j (z j)) := by
  filter_upwards [h.bound] with j hj
  intro S b hs
  have hm := hj ⟨S,b,hs⟩
  simp only [discrepancy,selected] at hm
  have ht : (trial v d j (z j)).test S = (trial v d j 0).test S + z j := by
    simp only [trial,experiment,Trial.test]
    ring
  rw [ht]
  have hx := neg_le_abs ((trial v d j 0).test S - square v j S)
  have hy := le_abs_self (hsSq (S.residual (w j).Y (if b then v.D j else v.T j)) - square v j S)
  constructor
  · linarith only [hm,hx,abs_nonneg
      (hsSq (S.residual (w j).Y (if b then v.D j else v.T j)) - square v j S)]
  · linarith only [hm,hx,hy]

theorem Controls.nonneg {j : ℕ} {T : Trial I (w j).A} (h : Controls v a j T)
    {S : GainMap I} {b : Bool} (hs : Admissible u B E a S b) : 0 ≤ T.test S :=
  (hsSq_nonneg _).trans (h S b hs).1

end StrongAdditivity.IntegralProbe
