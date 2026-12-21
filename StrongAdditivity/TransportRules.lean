import StrongAdditivity.Compatible

/-! # Reversing and concatenating the transport equations -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y Z : SeqMat A} {f : Bridge s X Y} {g : Bridge s Y Z}
    {P : Wire s X X} {Q : Wire s Y Y} {R : Wire s Z Z}

theorem Bridge.push_reverse (h : (f.push P).Same Q) : (f.symm.push Q).Same P := by
  have he := f.symm.push_same h.symm
  change (f.symm.push Q).Same (f.back.comp ((f.push P).comp f.toWire)) at he
  rwa [f.push_map P,← Wire.assoc,f.reverse,Wire.id_comp] at he

theorem Bridge.push_chain (h₁ : (f.push P).Same Q) (h₂ : (g.push Q).Same R) :
    ((g.comp f).push P).Same R := by
  rw [comp_push]
  exact (g.push_same h₁).trans h₂

def Wire.Mutual (P Q : Wire s X X) : Prop := (P.comp Q).Same (Q.comp P)

theorem Wire.Mutual.symm {P Q : Wire s X X} (h : P.Mutual Q) : Q.Mutual P :=
  Wire.Same.symm h

theorem Wire.Mutual.refl (P : Wire s X X) : P.Mutual P := Wire.Same.refl _

theorem Bridge.loop (f : Bridge s X X) (P : Wire s X X) :
    (f.push P).Same P ↔ f.toWire.Mutual P := f.push_iff

namespace Regulation.Samples
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k : I} {T : w.Family}

def Single (w : u.Samples K C) (o : I) : Prop :=
  ∃ B : w.EndAt o, (∀ T : w.Family, w.Compatible T → B.Mutual (T o)) ∧
    ∀ N : w.EndAt o, B.Mutual N → ∃ T : w.Family, w.Compatible T ∧ T o = N

theorem reverse_row {h : u.row.mate i = k}
    (he : ((w.rowBridge i k h).push (T i)).Same (T k)) :
    ((w.rowBridge k i ((u.row.mate_eq).mpr h.symm)).push (T k)).Same (T i) :=
  by
    have h' := Bridge.push_reverse (f := w.rowBridge i k h) (P := T i) (Q := T k) he
    have hb : w.rowBridge k i ((u.row.mate_eq).mpr h.symm) = (w.rowBridge i k h).symm := rfl
    rw [hb]
    exact h'

theorem reverse_col {h : u.col.mate i = k}
    (he : ((w.colBridge i k h).push (T i)).Same (T k)) :
    ((w.colBridge k i ((u.col.mate_eq).mpr h.symm)).push (T k)).Same (T i) :=
  by
    have h' := Bridge.push_reverse (f := w.colBridge i k h) (P := T i) (Q := T k) he
    have hb : w.colBridge k i ((u.col.mate_eq).mpr h.symm) = (w.colBridge i k h).symm := rfl
    rw [hb]
    exact h'

end Regulation.Samples
end StrongAdditivity
