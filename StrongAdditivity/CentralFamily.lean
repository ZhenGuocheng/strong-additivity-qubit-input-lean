import StrongAdditivity.PartitionCommutators
import StrongAdditivity.HermitianComponents
import StrongAdditivity.AlmostFamily

/-! # The normalized Hermitian family and its fixed central weight -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Filter DecayScale
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]
    {s : DecayScale} {X Y H G Z V D : SeqMat A} {P : SeqPinch A}
variable {I : Type} {R : I → SeqMat A} {U : SeqMat A} {v : I}

/-- A family of Hermitian matrices with a fixed central weight. -/
structure CentralFamily (s : DecayScale) (D : SeqMat A) (M : I → SeqMat A)
    : Prop extends s.AlmostFamily D M where
  central : ∀ i, D * M i = M i * D

def normalizedSet (P : SeqPinch A) (R : I → SeqMat A) (U : SeqMat A) :
    I ⊕ Bool → SeqMat A
  | .inl i => P.scaled (R i)
  | .inr b => component (partCoeff b) (P.pin U)

namespace LogPartition
variable (h : LogPartition s P R v U)
include h

theorem central (i : I ⊕ Bool) : P.rounded * normalizedSet P R U i =
    normalizedSet P R U i * P.rounded := by
  rcases i with i|b
  · exact (SeqPinch.rounded_scaled h.positive (R i)).trans (SeqPinch.scaled_rounded h.positive (R i)).symm
  · exact component_commute P.rounded_adj (P.comm U) _

theorem set_poly (i : I ⊕ Bool) : s.Poly (normalizedSet P R U i) := by
  rcases i with i|b
  · exact h.Z_poly i
  · exact component_poly h.V_poly _

theorem family : CentralFamily s P.rounded (normalizedSet P R U) where
  bound := h.mass
  self := P.rounded_adj
  herm := by
    rintro (i|b)
    · exact h.Z_self i
    · exact component_self _ _
  control := fun i => ⟨h.set_poly i,Near.of_eq _ (h.central i)⟩
  pair := by
    rintro (i|a) (k|b)
    · exact h.ZZ i k
    · exact component_pair (h.ZV i) (h.ZV_adj i) _
    · exact (component_pair (h.ZV k) (h.ZV_adj k) _).symm
    · exact component_normal h.normal _ _
  central := h.central

end LogPartition

end StrongAdditivity
