import StrongAdditivity.IntegralComparison
import StrongAdditivity.TestLine

/-! # A common nonnegative slack for the squared logarithmic errors -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Regulation Regulation.Samples
variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    (v : w.Probe) (d : w.Cut)

variable {a : ℝ}

def trial (j : ℕ) (z : ℝ) := experiment (w j).Y (v.N j) (v.W j) (d.rate j) z

def square (j : ℕ) (S : GainMap I) := hsSq (S.jump (w j).Y (v.D j) (v.T j))

def discrepancy (j : ℕ) (P : Component u B E a) :=
  |(trial v d j 0).test P.map - square v j P.map| +
  |hsSq (P.map.residual (w j).Y (selected v j P)) - square v j P.map|

variable [Nonempty I]

theorem discrepancy_bound (ha : 0 < a) (ha' : a ≤ 1) (he : Close v d)
    (P : ℕ → Component u B E a) :
    w.scale.Negligible (fun j => d.rate j ^ 2) (fun j => discrepancy v d j (P j)) := by
  let _ : ∀ j, Nonempty (w j).A := fun j =>
    nonempty_of_mass (by linarith [(w j).lower] : 0 < tupleMass (w j).Y)
  have h := comparison v d ha ha' he P
  have h₁ := ((DecayScale.Moderate.const w.scale 2).mul_negligible h.weighted_error_sq).add
    (line_error v d (S := fun j => (P j).map) (fun j => (P j).ok.factor))
  have h₂ := h.nResidual.replace_mass (d.fast_rate.moderate.pow 2)
    (fun j => pow_pos (d.pos j) 2) h.mJump
  apply DecayScale.Negligible.add
  · apply h₁.mono
    refine Eventually.of_forall fun j => ?_
    rw [abs_abs]
    have ht := test_identity (S := (P j).map) (v.actions j) (P j).ok.row (P j).ok.col
      (d.rate j) 0
    dsimp only at ht
    rw [sub_zero] at ht
    exact (congrArg abs ht).le
  · exact h₂.mono (Eventually.of_forall fun _ => (abs_abs _).le)

structure Slack (a : ℝ) (z : ℕ → ℝ) : Prop where
  nonneg : ∀ j, 0 ≤ z j
  small : w.scale.Negligible (fun j => d.rate j ^ 2) z
  bound : ∀ᶠ j in atTop, ∀ P : Component u B E a, discrepancy v d j P ≤ z j

theorem slack_exists (ha : 0 < a) (ha' : a ≤ 1) (he : Close v d) :
    ∃ z, Slack v d a z := by
  let i : I := Classical.arbitrary I
  let _ : Nonempty (Component u B E a) :=
    ⟨⟨_,true,(pair u B E i ha ha' zero_le_one le_rfl).1⟩⟩
  obtain ⟨f,hf,hp,hb⟩ := uniform_majorant
    (fun j (P : Component u B E a) => discrepancy v d j P / d.rate j^2)
    (fun P => discrepancy_bound v d ha ha' he P)
  refine ⟨fun j => f j * d.rate j ^ 2,fun j => mul_nonneg (hp j) (sq_nonneg _),?_,?_⟩
  · unfold DecayScale.Negligible
    simpa only [mul_div_cancel_right₀ _ (pow_pos (d.pos _) 2).ne'] using hf
  filter_upwards [hb] with j hj
  intro P
  exact (div_le_iff₀ (pow_pos (d.pos j) 2)).mp ((le_abs_self _).trans (hj P))

end StrongAdditivity.IntegralProbe
