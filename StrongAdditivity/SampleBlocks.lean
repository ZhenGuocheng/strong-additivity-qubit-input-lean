import StrongAdditivity.LinkInverse
import StrongAdditivity.NearSequence
import StrongAdditivity.Samples

/-! # Each sample block is invertible, with controlled changes of coordinates -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT Filter Topology
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} (w : u.Samples K C)

abbrev Sizes (w : u.Samples K C) := fun j => (w j).A

def block (i : I) : SeqMat w.Sizes := fun j => (w j).Y i

theorem block_unit (i : I) (j : ℕ) : IsUnit (w.block i j) :=
  gram_unit (pd_of_lower (w j).pos ((w j).floor i).1)

theorem block_inv (i : I) : w.block i * (w.block i)⁻¹ = 1 :=
  funext fun j => Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (w.block_unit i j))

theorem inv_block (i : I) : (w.block i)⁻¹ * w.block i = 1 :=
  funext fun j => Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (w.block_unit i j))

theorem block_hs (i : I) : w.scale.Moderate fun j => HS (w.block i j) := by
  apply (DecayScale.Moderate.const w.scale (√2)).of_bound
  exact Eventually.of_forall fun j => (abs_of_nonneg (HS_nonneg _)).trans_le
    ((HS_le_mass (w j).Y i).trans (Real.sqrt_le_sqrt (w j).upper))

theorem row_change (i k : I) (h : u.row.mate k = i) :
    w.scale.Poly ((w.block k)⁻¹ * w.block i) := by
  apply (DecayScale.Moderate.inv_scale w.scale).sqrt.of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  subst i
  exact row_change_bound (w.block_unit k j) (w.scale.pos j) ((w j).compare.1 k)

theorem col_change (i k : I) (h : u.col.mate i = k) :
    w.scale.Poly (w.block k * (w.block i)⁻¹) := by
  apply (DecayScale.Moderate.inv_scale w.scale).sqrt.of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (norm_nonneg _)]
  subst k
  exact col_change_bound (w.block_unit i j) (w.scale.pos j) ((w j).compare.2 i)

end StrongAdditivity.Regulation.Samples
