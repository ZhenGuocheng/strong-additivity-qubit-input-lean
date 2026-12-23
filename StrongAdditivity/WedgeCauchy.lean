import StrongAdditivity.WedgeForm

/-! # Cauchy–Schwarz over the moving and the three fixed columns -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {x y : Fin 3 → ℝ} {ε : ℝ} {H Y : RMat}

def fixedDiagonal (H : RMat) := ∑ i, H i i ^ 2

theorem fixed_cauchy (H : RMat) (hs : Yᵀ = -Y) (r : ℝ) :
    2*r*pair H Y ≤ (pair H H - fixedDiagonal H) + r^2*pair Y Y := by
  rw [pair_sum,pair_sum,pair_sum,fixedDiagonal,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [sum_cycle _ i, sum_cycle (fun j => H i j * H i j) i,
    sum_cycle (fun j => Y i j * Y i j) i, skew_trace hs]
  linarith only [sq_nonneg (H i (i+1) - r * Y i (i+1)),
    sq_nonneg (H i (i+2) - r * Y i (i+2))]

namespace Axes
variable (e : Axes (gram x y ε))

def columnsKept (e : Axes (gram x y ε)) (H : RMat) :=
  ∑ i, kept H i (x i) (y i) (e.price i)

def augmented (e : Axes (gram x y ε)) (H : RMat) :=
  e.columnsKept H + ε * fixedDiagonal H

theorem sum_square (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hε : 0 < ε)
    (hh : Hᵀ = H) (hs : Yᵀ = -Y) (r : ℝ) :
    2*r*(pair (gram x y ε * H - H * gram x y ε) Y / 2) ≤
      pair H (gram x y ε * H) - e.augmented H + r^2 * e.wedgeForm Y := by
  have hm := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    wedge_cauchy H hs i (hx i) (hy i) (e.price_pos hx hy hε i) r
  simp only [lost, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at hm
  have hf := mul_le_mul_of_nonneg_left (fixed_cauchy H hs r) hε.le
  rw [comm_pair e.symm hh hs,gram_pair,gram_pair,augmented,columnsKept,wedgeForm]
  linarith only [hm,hf]

theorem wedge_cs (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hε : 0 < ε)
    (hh : Hᵀ = H) (hs : Yᵀ = -Y) :
    (pair (gram x y ε * H - H * gram x y ε) Y / 2)^2 ≤
      (pair H (gram x y ε * H) - e.augmented H) * e.wedgeForm Y :=
  cauchy_form (e.sum_square hx hy hε hh hs)

end Axes

end Six

end StrongAdditivity
