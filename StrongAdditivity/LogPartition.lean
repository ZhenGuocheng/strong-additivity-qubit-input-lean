import StrongAdditivity.ScaledSequence
import StrongAdditivity.TracePair

/-! # The common compression and its error bounds on every weight -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H G Z V D : SeqMat A} {P : SeqPinch A}
variable {I : Type} {R : I → SeqMat A} {U : SeqMat A} {v : I}

theorem SeqPinch.right_fixed (h : P.pin G = G) (X : SeqMat A) :
    P.pin (X*G) = P.pin X * G := by simpa only [h] using P.pin_mul X G

theorem SeqPinch.left_fixed (h : P.pin G = G) (X : SeqMat A) :
    P.pin (G*X) = G * P.pin X := by simpa only [h] using P.pin_mul_left G X

/-- Information at the common translation before dividing by the block weights. -/
structure LogPartition (s : DecayScale) (P : SeqPinch A) (R : I → SeqMat A)
    (v : I) (U : SeqMat A) : Prop where
  unit : UnitarySeq U
  positive : ∀ j k, 0 < (P j).value k
  mass : s.HSBound P.rounded
  bounded : ∀ i, s.HSBound (R i)
  fixed : P.pin (R v) = R v
  base_lo : s.SquareLE P.rounded (R v)
  base_hi : s.SquareLE (R v) P.rounded
  compare : ∀ i, s.SquareLE (R i) (R v)
  root_cut : ∀ i, s.Near (R i) (P.pin (R i))
  left_cut : s.Near (R v * U) (R v * P.pin U)
  right_cut : s.Near (U * R v) (P.pin U * R v)
  polar_comm : ∀ i, s.Near (R i * U) (U * R i)
  trace_comm : ∀ i k, s.Fast (fun j => traceNorm (commMat (R i j) (R k j)))

namespace LogPartition
variable (h : LogPartition s P R v U)
include h

theorem left (i : I) : s.Near (R i * U) (R i * P.pin U) :=
  (h.compare i).left h.left_cut

theorem right (i : I) : s.Near (U * R i) (P.pin U * R i) :=
  (h.compare i).right h.right_cut

theorem compressed_left (i : I) : s.Near (P.pin (R i) * U) (P.pin (R i) * P.pin U) :=
  ((h.compare i).pin h.fixed).left h.left_cut

theorem compressed_right (i : I) : s.Near (U * P.pin (R i)) (P.pin U * P.pin (R i)) :=
  ((h.compare i).pin h.fixed).right h.right_cut

theorem V_poly : s.Poly (P.pin U) := P.poly (h.unit.poly s)

theorem Z_poly (i : I) : s.Poly (P.scaled (R i)) :=
  SeqPinch.scaled_poly ((h.compare i).trans h.base_hi) h.positive

theorem Z_self (i : I) : seqAdj (P.scaled (R i)) = P.scaled (R i) :=
  P.scaled_self (h.compare i).left_self

theorem ZV (i : I) : s.WComm P.rounded (P.scaled (R i)) (P.pin U) := by
  rw [WComm,mul_assoc,← P.comm,← mul_assoc,SeqPinch.scaled_rounded h.positive,
    mul_assoc,SeqPinch.scaled_rounded h.positive]
  exact ((h.root_cut i).symm.right h.V_poly).trans ((h.left i).symm.trans
    ((h.polar_comm i).trans ((h.right i).trans ((h.root_cut i).left h.V_poly))))

end LogPartition

end StrongAdditivity
