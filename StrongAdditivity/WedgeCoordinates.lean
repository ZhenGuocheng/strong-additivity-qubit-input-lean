import StrongAdditivity.PlaneBlock
import StrongAdditivity.MeanGap

/-! # Skew adjoint and the perpendicular coordinate of a moving column -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

/-- Unnormalized projections onto (x,−y) and (y,x) in the moving plane. -/
def along (H : RMat) (i : Fin 3) (x y : ℝ) :=
  x * rowMix H i x y i - y * rowMix H i x y (i+1)
def across (H : RMat) (i : Fin 3) (x y : ℝ) :=
  y * rowMix H i x y i + x * rowMix H i x y (i+1)

theorem pair_transpose (X Y : RMat) : pair Xᵀ Yᵀ = pair X Y := by
  simp only [pair_sum,Matrix.transpose_apply]
  exact Finset.sum_comm

theorem comm_pair (ha : Aᵀ = A) (hh : Hᵀ = H) (hy : Yᵀ = -Y) :
    pair (A*H-H*A) Y = 2 * pair H (A*Y) := by
  have he := pair_transpose Y (A*H)
  rw [hy,Matrix.transpose_mul,hh,ha] at he
  have hn : pair Y (H*A) = -pair Y (A*H) := by
    rw [← he]
    simp only [pair, Matrix.transpose_neg, Matrix.neg_mul, trace_neg, neg_neg]
  rw [pair_symm, pair_sub, hn]
  have hb : pair Y (A*H) = pair H (A*Y) := by
    rw [pair_symm,pair,Matrix.transpose_mul,ha,Matrix.mul_assoc,pair]
  rw [hb]
  ring

theorem skew_balance (A : RMat) (hy : Yᵀ = -Y) :
    pair Y (Y*A) = pair Y (A*Y) := by
  rw [pair,pair,hy,Matrix.neg_mul,Matrix.neg_mul,trace_neg,trace_neg,Matrix.trace_mul_comm Y (Y*A),
    Matrix.mul_assoc]

theorem cross_entries (hy : Yᵀ = -Y) (i : Fin 3) (x y : ℝ) :
    rowMix Y i x y i = y * Y i (i+1) ∧ rowMix Y i x y (i+1) = x * Y i (i+1) := by
  have hs : Y (i+1) i = -Y i (i+1) := congrArg (fun M : RMat => M i (i+1)) hy
  simp [rowMix,skew_trace hy,hs]

theorem cross_pair (H : RMat) (hy : Yᵀ = -Y) (i : Fin 3) (x y : ℝ) :
    pair H (atom i x y * Y) = across H i x y * Y i (i+1) +
      rowMix H i x y (i+2) * rowMix Y i x y (i+2) := by
  obtain ⟨h₁,h₂⟩ := cross_entries hy i x y
  rw [atom_pair,sum_cycle _ i,h₁,h₂,across]
  ring

theorem wedge_adjoint (hh : Hᵀ = H) (hy : Yᵀ = -Y) (i : Fin 3) (x y : ℝ) :
    pair (atom i x y*H - H*atom i x y) Y / 2 =
      across H i x y * Y i (i+1) + rowMix H i x y (i+2) * rowMix Y i x y (i+2) := by
  have hs : (atom i x y)ᵀ = atom i x y := planeBlock_symm _ _ _ _
  rw [comm_pair hs hh hy,cross_pair _ hy]
  ring

end Six

end StrongAdditivity
