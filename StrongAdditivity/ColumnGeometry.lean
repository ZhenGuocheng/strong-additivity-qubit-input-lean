import StrongAdditivity.WedgeCoordinates
import StrongAdditivity.ColumnWeights

/-! # Primal and inverse quadratic forms on the perpendicular plane -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}
variable {x y κ : ℝ}

/-- Contribution of one column to (column), with both projections unnormalized. -/
def kept (H : RMat) (i : Fin 3) (x y κ : ℝ) :=
  (along H i x y ^ 2 + turn x y / (turn x y + κ) * across H i x y ^ 2) / colWeight x y

def lost (H : RMat) (i : Fin 3) (x y κ : ℝ) :=
  pair H (atom i x y * H) - kept H i x y κ

def wedgeTerm (Y : RMat) (i : Fin 3) (x y κ : ℝ) :=
  pair Y (atom i x y * Y) + 2*x*y / κ * Y i (i+1)^2

theorem projections (H : RMat) (i : Fin 3) (x y : ℝ) :
    along H i x y ^ 2 + across H i x y ^ 2 =
      colWeight x y * (rowMix H i x y i ^ 2 + rowMix H i x y (i+1) ^ 2) := by
  unfold along across colWeight
  ring

theorem column_norm (H : RMat) (i : Fin 3) (hx : 0 < x) (y : ℝ) :
    pair H (atom i x y * H) =
      (along H i x y ^ 2 + across H i x y ^ 2) / colWeight x y + rowMix H i x y (i+2)^2 := by
  rw [atom_pair, sum_cycle _ i, projections, mul_div_cancel_left₀ _ (weight_pos hx y).ne']
  ring

theorem lost_eq (H : RMat) (i : Fin 3) (hx : 0 < x) (hy : 0 < y) (hk : 0 < κ) :
    lost H i x y κ = across H i x y ^ 2 / allowance x y κ + rowMix H i x y (i+2)^2 := by
  rw [lost, column_norm H i hx, kept, allowance_eq hx y hk]
  have hw := weight_pos hx y
  have hu := turn_pos hx hy
  field_simp
  ring

theorem wedge_term_eq (hy : Yᵀ = -Y) (i : Fin 3) (x y κ : ℝ) :
    wedgeTerm Y i x y κ = allowance x y κ * Y i (i+1)^2 + rowMix Y i x y (i+2)^2 := by
  obtain ⟨h₁,h₂⟩ := cross_entries hy i x y
  rw [wedgeTerm, atom_pair, sum_cycle _ i,h₁,h₂,allowance,colWeight]
  ring

theorem wedge_cauchy (H : RMat) (hs : Yᵀ = -Y) (i : Fin 3) (hx : 0 < x)
    (hy : 0 < y) (hk : 0 < κ) (r : ℝ) :
    2*r*pair H (atom i x y * Y) ≤ lost H i x y κ + r^2*wedgeTerm Y i x y κ := by
  rw [cross_pair H hs, lost_eq H i hx hy hk, wedge_term_eq hs]
  have h₁ := weighted_square (allowance_pos hx hy hk) (across H i x y) (r * Y i (i+1))
  have h₂ := sq_nonneg (rowMix H i x y (i+2) - r*rowMix Y i x y (i+2))
  linarith only [h₁,h₂]

end Six

end StrongAdditivity
