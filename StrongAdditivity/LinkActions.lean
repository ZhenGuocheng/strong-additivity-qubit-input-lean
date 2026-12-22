import StrongAdditivity.FamilyLinks
import StrongAdditivity.LinkWeights
import StrongAdditivity.PolarSequence

/-! # The row and column actions in the probe and transport statements -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}

abbrev Operators (w : u.Samples K C) := I → SeqMat w.Sizes

/-- The hypotheses of the paper, with the right action written without an adjoint.
All three norm bounds refer to the operator norm. -/
structure LinkActions (w : u.Samples K C) (N W : w.Operators) : Prop where
  row : ∀ i, N (u.row.mate i) = N i
  col : ∀ i, W (u.col.mate i) = W i
  left : ∀ i, w.scale.Poly (N i)
  right : ∀ i, w.scale.Poly (W i)
  relative : ∀ i, w.scale.Poly ((rootSeq (w.block i))⁻¹ * N i * rootSeq (w.block i))
  agree : ∀ i, w.scale.Near (N i * w.block i) (w.block i * W i)

theorem root_inverse (w : u.Samples K C) (i : I) :
    rootSeq (w.block i) * (rootSeq (w.block i))⁻¹ = 1 := by
  funext j
  have h : IsUnit (leftRoot (w.block i j)) := by
    apply isUnit_of_mul_isUnit_left (y := leftRoot (w.block i j))
    rw [leftRoot_sq]
    exact (pd_of_lower (w j).pos ((w j).floor i).1).isUnit
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h)

namespace LinkActions
variable {N W : w.Operators} (h : w.LinkActions N W)

def family (i : I) : w.EndAt i where
  L := N i
  R := seqAdj (polarSeq (w.block i)) *
    ((rootSeq (w.block i))⁻¹ * N i * rootSeq (w.block i)) * polarSeq (w.block i)
  left := h.left i
  right := (((polar_unit _).adj.poly _).mul (h.relative i)).mul ((polar_unit _).poly _)
  map := by
    have he : w.block i * seqAdj (polarSeq (w.block i)) = rootSeq (w.block i) := by
      conv_lhs => lhs; rw [← polar_left (w.block i)]
      rw [mul_assoc,(polar_unit _).right,mul_one]
    rw [← mul_assoc,← mul_assoc,he,← mul_assoc,← mul_assoc,root_inverse,one_mul,
      mul_assoc,polar_left]

theorem compatible : w.Compatible h.family := by
  constructor
  · intro i
    change w.scale.Near (N i * _) (N (u.row.mate i) * _)
    rw [h.row]
  · intro i
    rw [← (h.family i).map]
    refine (h.agree i).trans ?_
    have he := h.agree (u.col.mate i)
    rw [h.col] at he
    apply move_col (u.col.flip i)
    rw [← (h.family (u.col.mate i)).map]
    exact he.symm

end LinkActions

end StrongAdditivity.Regulation.Samples
