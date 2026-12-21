import StrongAdditivity.PolarBridge
import StrongAdditivity.Central

/-! # Commutation under changes of coordinates -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y : SeqMat A}

namespace Wire

theorem Mutual.replace {P Q T : Wire s X X} (h : P.Mutual Q) (hg : Q.Same T) :
    P.Mutual T :=
  (hg.symm.left P).trans (Same.trans h (hg.right P))

theorem Mutual.comp {P Q T : Wire s X X} (h : P.Mutual T) (hg : Q.Mutual T) :
    (P.comp Q).Mutual T := by
  rw [Mutual,assoc]
  refine (Same.left hg P).trans ?_
  rw [← assoc,← assoc]
  exact Same.right h Q

end Wire

namespace Bridge

variable (f : Bridge s X Y)

theorem back_L (h : UnitarySeq f.toWire.L) : f.back.L = seqAdj f.toWire.L := by
  have he : f.toWire.L * f.back.L = 1 := congrArg Wire.L f.cancel
  calc
    _ = seqAdj f.toWire.L * f.toWire.L * f.back.L := by rw [h.left,one_mul]
    _ = _ := by rw [mul_assoc,he,mul_one]

theorem push_unitary (h : UnitarySeq f.toWire.L) (P : Wire s X X) :
    (f.push P).L = f.toWire.L * P.L * seqAdj f.toWire.L := by
  change f.toWire.L * (P.L * f.back.L) = _
  rw [f.back_L h,mul_assoc]

theorem push_product (P Q : Wire s X X) : (f.push P).comp (f.push Q) = f.push (P.comp Q) := by
  rw [push,push,push,Wire.assoc,Wire.assoc,← Wire.assoc f.back f.toWire,
    f.reverse,Wire.id_comp,Wire.assoc]

theorem push_mutual {P Q : Wire s X X} (h : P.Mutual Q) :
    (f.push P).Mutual (f.push Q) := by
  rw [Wire.Mutual,f.push_product,f.push_product]
  exact f.push_same h

theorem push_adj {P Q : Wire s X X} (hu : UnitarySeq f.toWire.L) (h : Q.L = seqAdj P.L) :
    (f.push Q).L = seqAdj (f.push P).L := by
  rw [f.push_unitary hu,f.push_unitary hu,h,seqAdj_mul,seqAdj_mul,seqAdj_adj,mul_assoc]

end Bridge
end StrongAdditivity
