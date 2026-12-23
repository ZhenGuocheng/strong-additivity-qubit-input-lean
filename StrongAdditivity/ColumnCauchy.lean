import StrongAdditivity.ColumnDot
import StrongAdditivity.ColumnEstimate

/-! # Weighted Cauchy–Schwarz for the first variation -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {x y : Fin 3 → ℝ} {ε : ℝ} {H Y : RMat}

def variation (x y a b : Fin 3 → ℝ) :=
  ∑ i, planeBlock i (a i) (b i) (crossV (x i) (y i) (a i) (b i))

theorem variation_symm (x y a b : Fin 3 → ℝ) : (variation x y a b)ᵀ = variation x y a b := by
  simp only [variation,Fin.sum_univ_three,Matrix.transpose_add,planeBlock_symm]

theorem dot (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hh : Hᵀ = H) (a b : Fin 3 → ℝ) :
    pair (variation x y a b) H = ∑ i, columnDot H i (x i) (y i) (a i) (b i) := by
  rw [pair_symm]
  simp only [variation,Fin.sum_univ_three,pair_add,fun i => column_dot hh i (hx i) (hy i)]

namespace Axes
variable (e : Axes (gram x y ε))

def motionEnergy (e : Axes (gram x y ε)) (a b : Fin 3 → ℝ) :=
  ∑ i, columnCost (x i) (y i) (a i) (b i) (e.price i)

theorem energy_nonneg (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hε : 0 < ε)
    (a b : Fin 3 → ℝ) : 0 ≤ e.motionEnergy a b :=
  Finset.sum_nonneg fun i _ => cost_nonneg (hx i) (hy i) _ _ (e.price_pos hx hy hε i)

theorem column_cs (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hε : 0 < ε)
    (hh : Hᵀ = H) (a b : Fin 3 → ℝ) :
    pair (variation x y a b) H ^ 2 ≤ e.motionEnergy a b * pair H (e.omega H) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (e.column hx hy hε hh)
    (e.energy_nonneg hx hy hε a b))
  rw [dot hx hy hh]
  apply cauchy_form
  intro r
  rw [motionEnergy,columnsKept,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ =>
    column_square H i (hx i) (hy i) (e.price_pos hx hy hε i) (a i) (b i) r

theorem hessian_bound (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hε : 0 < ε)
    (a b : Fin 3 → ℝ) :
    pair (variation x y a b) (e.L (variation x y a b)) ≤ e.motionEnergy a b := by
  have hh : (e.L (variation x y a b))ᵀ = e.L (variation x y a b) := by
    rw [e.L_transpose,variation_symm]
  have hc := e.column_cs hx hy hε hh a b
  rw [e.omega_L, pair_symm (e.L _)] at hc
  exact cauchy_cancel (e.L_nonneg _) (e.energy_nonneg hx hy hε a b) hc

end Axes

end Six

end StrongAdditivity
