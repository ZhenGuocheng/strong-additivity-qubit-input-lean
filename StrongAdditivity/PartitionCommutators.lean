import StrongAdditivity.WeightedInterpolation
import StrongAdditivity.PinchDefect
import StrongAdditivity.LogPartition
import StrongAdditivity.TraceTransfer

/-! # The three weighted commutator bounds after compression -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H G Z V D : SeqMat A} {P : SeqPinch A}
variable {I : Type} {R : I → SeqMat A} {U : SeqMat A} {v : I}

namespace LogPartition
variable (h : LogPartition s P R v U)
include h

theorem ZZ_one (i k : I) :
    s.Fast (fun j => weightedOne (P.rounded j)
      (commMat (P.scaled (R i) j) (P.scaled (R k) j))) := by
  have he (j : ℕ) := (P j).scaled_comm (h.positive j) (R i j) (R k j)
  simp only [SeqPinch.rounded,SeqPinch.scaled,he]
  exact trace_transfer (h.trace_comm i k) (h.bounded i) (P.bound (h.bounded k))
    (h.root_cut i) (h.root_cut k)

theorem ZZ (i k : I) : s.WComm P.rounded (P.scaled (R i)) (P.scaled (R k)) :=
  first_to_second P.rounded_adj (h.Z_poly i) (h.Z_poly k) (h.ZZ_one i k)

theorem normal_one :
    s.Fast (fun j => weightedOne (P.rounded j) (commMat (P.pin U j) ((P.pin U j)ᴴ))) := by
  have hl := h.base_lo.left h.left_cut
  have hr := h.base_lo.right h.right_cut
  rw [Near,← mul_sub] at hl
  rw [Near,← sub_mul] at hr
  have ha : s.Fast (fun j => HS ((U - P.pin U) j * P.rounded j)) := hr
  have hb : s.Fast (fun j => HS (P.rounded j * (U - P.pin U) j)) := hl
  apply ((ha.mul ha).add (hb.mul hb)).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [weightedOne,abs_of_nonneg (traceNorm_nonneg _),← sq,← sq]
  exact (P j).normal_defect (X := U j) (congrFun h.unit.left j) (congrFun h.unit.right j)

theorem normal : s.WComm P.rounded (P.pin U) (seqAdj (P.pin U)) :=
  first_to_second P.rounded_adj h.V_poly h.V_poly.adj h.normal_one

theorem ZV_adj (i : I) : s.WComm P.rounded (P.scaled (R i)) (seqAdj (P.pin U)) := by
  have he := DecayScale.Near.adj (h.ZV i)
  have hz := SeqPinch.commute (P.pin_scaled (R i))
  have hv := SeqPinch.commute (X := seqAdj (P.pin U)) (P := P) (by
    rw [P.pin_adj,P.pin_idem])
  rw [seqAdj_mul,seqAdj_mul,seqAdj_mul,seqAdj_mul,h.Z_self,P.rounded_adj] at he
  rw [← mul_assoc,hv,mul_assoc,hz,← mul_assoc,← mul_assoc P.rounded,hz,
    mul_assoc (P.scaled (R i)) P.rounded,hv,← mul_assoc (P.scaled (R i))] at he
  exact he.symm

end LogPartition

end StrongAdditivity
