import StrongAdditivity.WedgeCauchy

/-! # The augmented and ordinary column estimates -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {x y : Fin 3 → ℝ} {ε : ℝ} {H Y : RMat}

namespace Axes
variable (e : Axes (gram x y ε))

theorem column_augmented (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hε : 0 < ε)
    (hh : Hᵀ = H) :
    e.augmented H ≤ pair H (e.omega H) := by
  let Z := gram x y ε * H - H * gram x y ε
  let Y := e.solve Z
  have hs : Yᵀ = -Y := e.solve_skew (comm_skew e.symm hh)
  have hw := e.wedge hx hy hε hs
  change e.wedgeForm Y ≤ pair Y _ / 2 at hw
  rw [show gram x y ε * Y + Y * gram x y ε + (2:ℝ) • e.omega Y = Z from e.solve_eq Z,
    pair_symm] at hw
  have ha : 0 ≤ pair H (gram x y ε * H) - e.augmented H := by
    simpa only [mul_zero,zero_mul,zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,add_zero]
      using e.sum_square hx hy hε hh hs 0
  have hz : 0 ≤ pair Z Y / 2 := div_nonneg (e.solve_nonneg Z) (by norm_num)
  have hsq : (pair Z Y / 2)^2 ≤ (pair H (gram x y ε * H) - e.augmented H) * (pair Z Y / 2) :=
    (e.wedge_cs hx hy hε hh hs).trans (mul_le_mul_of_nonneg_left hw ha)
  have hc := cauchy_cancel hz ha hsq
  have hm : 2 * (pair H (gram x y ε * H) - pair H (e.omega H)) ≤ pair Z Y := e.logmean hh
  linarith only [hc,hm]

/-- Equation (column) after discarding the three fixed-column terms. -/
theorem column (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hε : 0 < ε) (hh : Hᵀ = H) :
    e.columnsKept H ≤ pair H (e.omega H) := by
  refine le_trans ?_ (e.column_augmented hx hy hε hh)
  exact le_add_of_nonneg_right
    (mul_nonneg hε.le (Finset.sum_nonneg fun _ _ => sq_nonneg _))

end Axes

end Six

end StrongAdditivity
