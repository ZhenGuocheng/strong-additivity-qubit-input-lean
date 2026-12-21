import StrongAdditivity.SampleBlocks
import StrongAdditivity.Bridge

/-! # The two invertible transports along an edge of the link graph -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT Filter Topology

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} (w : u.Samples K C)

def rowBridge (i k : I) (h : u.row.mate i = k) :
    Bridge w.scale (w.block i) (w.block k) where
  toWire := ⟨1,(w.block k)⁻¹ * w.block i,.one _,w.row_change i k ((u.row.mate_eq).mpr h.symm),
    by rw [one_mul,← mul_assoc,block_inv,one_mul]⟩
  back := ⟨1,(w.block i)⁻¹ * w.block k,.one _,w.row_change k i h,
    by rw [one_mul,← mul_assoc,block_inv,one_mul]⟩
  cancel := by
    apply Wire.ext
    · exact one_mul _
    · change (w.block k)⁻¹ * w.block i * ((w.block i)⁻¹ * w.block k) = 1
      rw [mul_assoc,← mul_assoc (w.block i),block_inv,one_mul,inv_block]
  reverse := by
    apply Wire.ext
    · exact one_mul _
    · change (w.block i)⁻¹ * w.block k * ((w.block k)⁻¹ * w.block i) = 1
      rw [mul_assoc,← mul_assoc (w.block k),block_inv,one_mul,inv_block]

def colBridge (i k : I) (h : u.col.mate i = k) :
    Bridge w.scale (w.block i) (w.block k) where
  toWire := ⟨w.block k * (w.block i)⁻¹,1,w.col_change i k h,.one _,
    by rw [mul_assoc,inv_block]⟩
  back := ⟨w.block i * (w.block k)⁻¹,1,w.col_change k i ((u.col.mate_eq).mpr h.symm),.one _,
    by rw [mul_assoc,inv_block]⟩
  cancel := by
    apply Wire.ext
    · change w.block k * (w.block i)⁻¹ * (w.block i * (w.block k)⁻¹) = 1
      rw [mul_assoc,← mul_assoc (w.block i)⁻¹,inv_block,one_mul,block_inv]
    · exact one_mul _
  reverse := by
    apply Wire.ext
    · change w.block i * (w.block k)⁻¹ * (w.block k * (w.block i)⁻¹) = 1
      rw [mul_assoc,← mul_assoc (w.block k)⁻¹,inv_block,one_mul,block_inv]
    · exact one_mul _

end StrongAdditivity.Regulation.Samples
