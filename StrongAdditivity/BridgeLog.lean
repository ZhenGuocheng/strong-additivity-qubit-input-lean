import StrongAdditivity.WireDerivative
import StrongAdditivity.MaskAdjoint
import StrongAdditivity.RootSequence
import StrongAdditivity.Bridge

/-! # Two adjoint representatives for the logarithmic difference across a bridge -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT Filter Topology

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y : SeqMat A}

theorem DecayScale.Poly.neg {M : SeqMat A} (h : s.Poly M) : s.Poly (-M) := by
  open scoped Matrix.Norms.L2Operator in
  simpa only [Poly,Pi.neg_apply,norm_neg] using h

def Wire.neg (P : Wire s X Y) : Wire s X Y :=
  ⟨-P.L,-P.R,P.left.neg,P.right.neg,by rw [neg_mul,mul_neg,P.map]⟩

namespace Bridge

variable (f : Bridge s X Y) (F : ∀ j, SquareFrame (X j)) (G : ∀ j, SquareFrame (Y j))
    (hx : s.Moderate fun j => HS (X j)) (hy : s.Moderate fun j => HS (Y j))

def sourceLog : Wire s X X := (f.back.truncate F G).comp f.toWire

def targetLog : Wire s X X := (f.back.comp (f.toWire.truncate G F)).neg

theorem source_adj_L (h : f.toWire.L = 1) (hb : f.back.L = 1) :
    (f.targetLog F G).L = seqAdj (f.sourceLog F G).L := by
  change -(f.back.L * (f.toWire.truncate G F).L) =
    seqAdj ((f.back.truncate F G).L * f.toWire.L)
  rw [hb,h,one_mul,mul_one]
  funext j
  simp only [Pi.neg_apply,Wire.truncate,seqAdj,h,hb,Pi.one_apply,SquareFrame.cutL_adj,
    conjTranspose_one]

theorem source_adj_R (h : f.toWire.R = 1) (hb : f.back.R = 1) :
    (f.targetLog F G).R = seqAdj (f.sourceLog F G).R := by
  change -(f.back.R * (f.toWire.truncate G F).R) =
    seqAdj ((f.back.truncate F G).R * f.toWire.R)
  rw [hb,h,one_mul,mul_one]
  funext j
  simp only [Pi.neg_apply,Wire.truncate,seqAdj,h,hb,Pi.one_apply,SquareFrame.cutR_adj,
    conjTranspose_one]

include hx hy

theorem source_left (h : f.toWire.L = 1) (hb : f.back.L = 1) :
    s.Near ((f.sourceLog F G).L * X) ((seqLogL X - seqLogL Y) * X) := by
  have he := ((f.back.derivative_truncate F G hy hx).left).right f.toWire.right
  have hm := f.toWire.map
  rw [h,one_mul] at hm
  rw [hb,mul_one,one_mul,mul_assoc,mul_assoc,← hm] at he
  change s.Near ((f.back.truncate F G).L * f.toWire.L * X) _
  rw [h,mul_one]
  exact he

theorem target_left (h : f.toWire.L = 1) (hb : f.back.L = 1) :
    s.Near ((f.targetLog F G).L * X) ((seqLogL X - seqLogL Y) * X) := by
  have he := (f.toWire.derivative_truncate G F hx hy).left.neg
  rw [h,mul_one,one_mul,← neg_mul,← neg_mul,neg_sub] at he
  change s.Near (-(f.back.L * (f.toWire.truncate G F).L) * X) _
  rw [hb,one_mul]
  exact he

theorem source_right (h : f.toWire.R = 1) (hb : f.back.R = 1) :
    s.Near (X * (f.sourceLog F G).R) (X * (seqLogR X - seqLogR Y)) := by
  have he := (f.back.derivative_truncate F G hy hx).right
  rw [hb,mul_one,one_mul] at he
  change s.Near (X * ((f.back.truncate F G).R * f.toWire.R)) _
  rw [h,mul_one]
  exact he

theorem target_right (h : f.toWire.R = 1) (hb : f.back.R = 1) :
    s.Near (X * (f.targetLog F G).R) (X * (seqLogR X - seqLogR Y)) := by
  have he := ((f.toWire.derivative_truncate G F hx hy).right.left f.back.left).neg
  have hm := f.back.map
  rw [hb,mul_one] at hm
  rw [h,mul_one,one_mul,← mul_assoc,← mul_assoc,hm,← mul_neg,← mul_neg,neg_sub] at he
  change s.Near (X * -(f.back.R * (f.toWire.truncate G F).R)) _
  rw [hb,one_mul]
  exact he

end Bridge
end StrongAdditivity
