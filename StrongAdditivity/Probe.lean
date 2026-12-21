import StrongAdditivity.FitMass
import StrongAdditivity.ActionCost
import StrongAdditivity.CutWindow

/-! # Polynomially bounded compatible row and column actions -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix Filter Topology

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {u : Regulation I} {K : I → Matrix B E ℂ}
    {C : CMatrix I} {w : u.Samples K C} {a : ℝ}

abbrev Tuples (w : u.Samples K C) := (j : ℕ) → I → CMatrix (w j).A

structure Probe (w : u.Samples K C) where
  N : w.Tuples
  W : w.Tuples
  b : ℕ → ℝ
  bound : w.scale.Moderate b
  actions : ∀ j, Actions u (w j).Y (N j) (W j) (b j)
  error : w.scale.Fast fun j =>
    √(tupleMass (act (N j) (w j).Y - revAct (W j) (w j).Y))

namespace Probe
variable (v : w.Probe)

def D : w.Tuples := fun j => act (v.N j) (w j).Y
def T : w.Tuples := fun j => revAct (v.W j) (w j).Y
def Q : w.Tuples := fun j => omegaBlocks (w j).Y (v.D j)

def fromRow (Z : w.Tuples) : w.Tuples := fun j => act (adjBlocks (v.N j)) (Z j)
def fromCol (Z : w.Tuples) : w.Tuples := fun j => revAct (adjBlocks (v.W j)) (Z j)

omit [DecidableEq I] [DecidableEq E] in
theorem adaptive : ∃ d : w.Cut, ∀ᶠ j in atTop, √(tupleMass (v.D j - v.T j)) ≤ d.rate j ^ 128 := by
  obtain ⟨d,hd⟩ := w.adaptive_power v.error 7
  refine ⟨d,?_⟩
  filter_upwards [hd] with j hj
  exact (le_abs_self _).trans hj

omit [DecidableEq I] [DecidableEq E] in
theorem mD : w.scale.Moderate (fun j => tupleMass (v.D j)) := by
  apply ((v.bound.pow 2).mul w.moderate_mass).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (tupleMass_nonneg _)]
  exact relative_mass (v.actions j).relativeN

omit [DecidableEq I] [DecidableEq E] in
theorem mQ : w.scale.Moderate (fun j => tupleMass (v.Q j)) := by
  apply (((DecayScale.Moderate.const w.scale 16).mul (v.bound.pow 2)).mul w.moderate_mass).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (tupleMass_nonneg _)]
  exact omega_mass (v.actions j).relativeN (pow_pos (v.actions j).pos _)

omit [DecidableEq I] [DecidableEq E] in
theorem mFromRow {Z : w.Tuples} (hz : w.scale.Moderate (fun j => tupleMass (Z j))) :
    w.scale.Moderate (fun j => tupleMass (v.fromRow Z j)) := by
  apply ((v.bound.pow 2).mul hz).of_bound
  exact Eventually.of_forall fun j =>
    (abs_of_nonneg (tupleMass_nonneg _)).trans_le ((v.actions j).mass_N (Z j))

omit [DecidableEq I] [DecidableEq E] in
theorem mFromCol {Z : w.Tuples} (hz : w.scale.Moderate (fun j => tupleMass (Z j))) :
    w.scale.Moderate (fun j => tupleMass (v.fromCol Z j)) := by
  apply ((v.bound.pow 2).mul hz).of_bound
  exact Eventually.of_forall fun j =>
    (abs_of_nonneg (tupleMass_nonneg _)).trans_le ((v.actions j).mass_W (Z j))

end Probe
end StrongAdditivity.Regulation.Samples
