import StrongAdditivity.SampleBlocks

/-! # Moving a rapidly vanishing difference from one endpoint to the other -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k : I} {M N : SeqMat w.Sizes}

theorem move_row (h : u.row.mate k = i)
    (he : w.scale.Near (M * w.block k) (N * w.block k)) :
    w.scale.Near (M * w.block i) (N * w.block i) := by
  have ht := he.right (w.row_change i k h)
  rw [mul_assoc,mul_assoc,← mul_assoc (w.block k),block_inv,one_mul] at ht
  exact ht

theorem move_col (h : u.col.mate k = i)
    (he : w.scale.Near (w.block k * M) (w.block k * N)) :
    w.scale.Near (w.block i * M) (w.block i * N) := by
  have ht := he.left (w.col_change k i h)
  rw [← mul_assoc,← mul_assoc,mul_assoc (w.block i),inv_block,mul_one] at ht
  exact ht

end StrongAdditivity.Regulation.Samples
