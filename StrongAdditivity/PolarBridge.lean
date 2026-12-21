import StrongAdditivity.PolarSequence
import StrongAdditivity.SampleBridge

/-! # Unitary changes of coordinates along column links -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y : SeqMat A}

def Bridge.dual (f : Bridge s X Y) : Bridge s (seqAdj Y) (seqAdj X) where
  toWire := f.toWire.dual
  back := f.back.dual
  cancel := by
    have hd : f.toWire.dual.comp f.back.dual = (f.back.comp f.toWire).dual := by
      apply Wire.ext <;> simp only [Wire.comp,Wire.dual,seqAdj_mul]
    rw [hd,f.reverse]
    apply Wire.ext <;> exact funext fun j => Matrix.conjTranspose_one
  reverse := by
    have hd : f.back.dual.comp f.toWire.dual = (f.toWire.comp f.back).dual := by
      apply Wire.ext <;> simp only [Wire.comp,Wire.dual,seqAdj_mul]
    rw [hd,f.cancel]
    apply Wire.ext <;> exact funext fun j => Matrix.conjTranspose_one

theorem polar_identity (X : SeqMat A) :
    polarSeq X * seqAdj X = X * seqAdj (polarSeq X) := by
  have h := congrArg seqAdj (polar_left X)
  rw [seqAdj_mul,rootSeq_adj] at h
  rw [← h,← mul_assoc,(polar_unit X).right,one_mul]
  conv_rhs => lhs; rw [← polar_left X]
  rw [mul_assoc,(polar_unit X).right,mul_one]

def polarBridge (s : DecayScale) (X : SeqMat A) : Bridge s (seqAdj X) X where
  toWire := ⟨polarSeq X,seqAdj (polarSeq X),(polar_unit X).poly s,(polar_unit X).adj.poly s,
    polar_identity X⟩
  back := ⟨seqAdj (polarSeq X),polarSeq X,(polar_unit X).adj.poly s,(polar_unit X).poly s,by
    have he := congrArg (fun M => seqAdj (polarSeq X) * M * polarSeq X) (polar_identity X)
    rw [← mul_assoc,(polar_unit X).left,one_mul,mul_assoc,mul_assoc,
      (polar_unit X).left,mul_one] at he
    exact he.symm⟩
  cancel := Wire.ext (polar_unit X).right (polar_unit X).left
  reverse := Wire.ext (polar_unit X).left (polar_unit X).right

namespace Regulation.Samples
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} (w : u.Samples K C)

def colUnit (i k : I) (h : u.col.mate i = k) : Bridge w.scale (w.block i) (w.block k) :=
  (polarBridge w.scale (w.block k)).comp
    ((w.colBridge i k h).symm.dual.comp (polarBridge w.scale (w.block i)).symm)

theorem colUnit_L (i k : I) (h : u.col.mate i = k) :
    (w.colUnit i k h).toWire.L = polarSeq (w.block k) * seqAdj (polarSeq (w.block i)) := by
  change _ * (seqAdj (1 : SeqMat w.Sizes) * _) = _
  rw [show seqAdj (1 : SeqMat w.Sizes) = 1 from funext fun j => Matrix.conjTranspose_one,one_mul]
  rfl

theorem colUnit_unit (i k : I) (h : u.col.mate i = k) :
    UnitarySeq (w.colUnit i k h).toWire.L := by
  rw [colUnit_L]
  exact (polar_unit _).mul (polar_unit _).adj

end Regulation.Samples
end StrongAdditivity
