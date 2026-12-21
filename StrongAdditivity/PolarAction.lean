import StrongAdditivity.ColumnStep
import StrongAdditivity.PolarBridge
import StrongAdditivity.PushCommutation
import StrongAdditivity.SequenceConjugation

/-! # Converting a right representative to a left representative by polar duality -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X D : SeqMat A} {P Q : Wire s X X}

def Wire.polar (P : Wire s X X) : Wire s X X := (polarBridge s X).push P.dual

theorem Wire.polar_adj (he : Q.R = seqAdj P.R) : Q.polar.L = seqAdj P.polar.L := by
  apply (polarBridge s X).push_adj (polar_unit X)
  exact congrArg seqAdj he

theorem Wire.polar_near (hd : seqAdj D = D) (he : s.Near (X * P.R) (X * D)) :
    s.Near (P.polar.L * X) (seqConj (polarSeq X) D * X) := by
  have hh := (remove_polar he).adj
  rw [seqAdj_mul,seqAdj_mul,rootSeq_adj,hd] at hh
  rw [polar,Bridge.push_unitary _ (polar_unit X)]
  change s.Near (polarSeq X * seqAdj P.R * seqAdj (polarSeq X) * X)
    (polarSeq X * D * seqAdj (polarSeq X) * X)
  rw [mul_assoc _ _ X,mul_assoc _ _ X,polar_cancel,mul_assoc,mul_assoc]
  exact hh.left ((polar_unit X).poly _)

theorem Wire.polar_same (hd : seqAdj D = D) (he : s.Near (X * P.R) (X * D))
    (hc : s.Near (rootSeq (seqAdj X) * D) (D * rootSeq (seqAdj X))) :
    P.polar.Same P := by
  rw [Same,P.map]
  refine (P.polar_near hd he).trans (DecayScale.Near.trans ?_ he.symm)
  rw [seqConj,mul_assoc,polar_cancel,mul_assoc]
  have ht := hc.symm.left ((polar_unit X).poly s)
  rwa [← mul_assoc _ (rootSeq (seqAdj X)) D,polar_right_seq] at ht

end StrongAdditivity
