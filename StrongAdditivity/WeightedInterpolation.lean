import StrongAdditivity.WeightedTrace
import StrongAdditivity.ScaledSequence

/-! # Cancellation of the two inverse factors and the weighted two-norm estimate -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {A : Type} [Fintype A] [DecidableEq A] {X Y Z D V : CMatrix A}
    {r b : ℝ}

namespace Pinching
variable (P : Pinching A)

theorem scaled_pair (hp : ∀ k, 0 < P.value k) (X Y : CMatrix A) :
    P.scaled X * P.scaled Y * P.round * P.round = P.cut X * P.cut Y := by
  rw [Matrix.mul_assoc (P.scaled X),P.scaled_round hp,Matrix.mul_assoc,← P.round_comm,
    ← Matrix.mul_assoc,P.scaled_round hp]

theorem scaled_comm (hp : ∀ k, 0 < P.value k) (X Y : CMatrix A) :
    weightedOne P.round (commMat (P.scaled X) (P.scaled Y)) =
      traceNorm (commMat (P.cut X) (P.cut Y)) := by
  rw [weightedOne,commMat,Matrix.sub_mul,Matrix.sub_mul,P.scaled_pair hp,P.scaled_pair hp,commMat]

end Pinching

open Filter DecayScale
variable {B : ℕ → Type} [∀ j, Fintype (B j)] [∀ j, DecidableEq (B j)]
    {s : DecayScale} {L R H : SeqMat B} {P : SeqPinch B}

theorem first_to_second (hh : seqAdj H = H) (hl : s.Poly L) (hr : s.Poly R)
    (he : s.Fast (fun j => weightedOne (H j) (commMat (L j) (R j)))) :
    s.WComm H L R := by
  rw [WComm,Near,← sub_mul]
  apply Fast.of_sq
  have hp : s.Poly (L*R - R*L) := (hl.mul hr).sub (hr.mul hl)
  apply (Moderate.mul_fast hp he).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact weighted_interpolation (D := H j) (congrFun hh j) (commMat (L j) (R j))

end StrongAdditivity
