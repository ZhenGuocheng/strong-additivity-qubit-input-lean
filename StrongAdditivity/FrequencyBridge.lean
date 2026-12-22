import StrongAdditivity.ImaginaryBridge
import StrongAdditivity.ModularTransport
import StrongAdditivity.UnitTransport

/-! # The bridge whose left action is the propagator at a chosen frequency -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}

def connectorBridge (w : u.Samples K C) (m : LinkKind) (i : I) :
    Bridge w.scale (w.block i) (w.block (neighbor u m i)) :=
  match m with
  | .row => w.rowBridge i (u.row.mate i) rfl
  | .col => w.colUnit i (u.col.mate i) rfl

theorem connectorBridge_L (w : u.Samples K C) (m : LinkKind) (i : I) :
    (w.connectorBridge m i).toWire.L = w.connector m (neighbor u m i) i := by
  cases m
  · rfl
  · exact w.colUnit_L i _ rfl

def frequencyBridge (w : u.Samples K C) (m : LinkKind) (i : I) (τ : ℕ → ℝ) :
    Bridge w.scale (w.block i) (w.block (neighbor u m i)) :=
  ((imaginaryBridge w.scale (w.block_unit (neighbor u m i)) τ).comp
    (w.connectorBridge m i)).comp (imaginaryBridge w.scale (w.block_unit i) (-τ))

theorem frequencyBridge_L (w : u.Samples K C) (m : LinkKind) (i : I) (τ : ℕ → ℝ) :
    (w.frequencyBridge m i τ).toWire.L = w.propagator m (neighbor u m i) i τ := by
  change powers _ _ * (w.connectorBridge m i).toWire.L * powers _ _ = _
  rw [connectorBridge_L]
  rfl

end StrongAdditivity.Regulation.Samples
