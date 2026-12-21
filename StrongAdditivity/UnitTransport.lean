import StrongAdditivity.ColumnTransport
import StrongAdditivity.PushCommutation

/-! # Composition of unitary transports and centrality of a closed path -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I}

/-- A change of left coordinates which intertwines all compatible actions
up to rapidly vanishing weighted error. -/
structure UnitTransport (w : u.Samples K C) (i k : I) where
  base : Bridge w.scale (w.block i) (w.block k)
  unit : UnitarySeq base.toWire.L
  map : ∀ P : w.Family, w.Compatible P → (base.push (P i)).Same (P k)

namespace UnitTransport

abbrev V (f : w.UnitTransport i k) := f.base.toWire.L

def refl (w : u.Samples K C) (i : I) : w.UnitTransport i i :=
  ⟨.refl _ _,.one _,fun P _ => by rw [Bridge.refl_push]⟩

def symm (f : w.UnitTransport i k) : w.UnitTransport k i :=
  ⟨f.base.symm, by
    change UnitarySeq f.base.back.L
    rw [f.base.back_L f.unit]
    exact f.unit.adj,fun P hp => Bridge.push_reverse (f.map P hp)⟩

def comp (g : w.UnitTransport k l) (f : w.UnitTransport i k) : w.UnitTransport i l :=
  ⟨g.base.comp f.base,g.unit.mul f.unit,fun P hp => Bridge.push_chain (f.map P hp) (g.map P hp)⟩

theorem symm_V (f : w.UnitTransport i k) : f.symm.V = seqAdj f.V := f.base.back_L f.unit

theorem comp_V (g : w.UnitTransport k l) (f : w.UnitTransport i k) :
    (g.comp f).V = g.V * f.V := rfl

def row (w : u.Samples K C) (h : u.row.mate i = k) : w.UnitTransport i k :=
  ⟨w.rowBridge i k h,.one _,fun _ hp => hp.row_push h⟩

def col [DecidableEq I] [DecidableEq E] [Nonempty I] (h : w.Hypotheses)
    (hk : u.col.mate i = k) : w.UnitTransport i k :=
  ⟨w.colUnit i k hk,w.colUnit_unit i k hk,fun _ hp => hp.unit_col h hk⟩

theorem central (f : w.UnitTransport i k) {N : w.EndAt i} (hn : w.Central i N) :
    w.Central k (f.base.push N) :=
  fun P hp => (f.base.push_mutual (hn P hp)).replace (f.map P hp)

theorem loop (f : w.UnitTransport i i) : w.Central i f.base.toWire :=
  fun P hp => (f.base.loop (P i)).mp (f.map P hp)

end UnitTransport
end StrongAdditivity.Regulation.Samples
