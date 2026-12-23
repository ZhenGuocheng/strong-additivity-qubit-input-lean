import StrongAdditivity.MeanOperators

/-! # Quadratic forms for the logarithm differential and its inverse -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

namespace Axes
variable (e : Axes A)

theorem L_nonneg (H : RMat) : 0 ≤ pair H (e.L H) := by
  rw [← pair_inside e.U,pair_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [e.L_entry,mul_left_comm,← sq]
  exact mul_nonneg (e.slope_pos _ _).le (sq_nonneg _)

theorem omega_nonneg (H : RMat) : 0 ≤ pair H (e.omega H) := by
  simpa only [e.L_omega,pair_symm (e.omega H) H] using e.L_nonneg (e.omega H)

theorem dual_bound (X Y : RMat) :
    2 * pair X Y ≤ pair X (e.L X) + pair Y (e.omega Y) := by
  rw [← pair_inside e.U X Y,← pair_inside e.U X (e.L X),← pair_inside e.U Y (e.omega Y)]
  simp only [pair_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [e.L_entry,e.omega_entry,e.slope]
  let m := meanLog (e.d j) (e.d i)
  have hm : 0 < m := mean_pos (e.pos j) (e.pos i)
  apply le_of_mul_le_mul_left _ hm
  change m * _ ≤ m * (_ * (m⁻¹ * _) + _ * (m * _))
  field_simp
  nlinarith [sq_nonneg (inside e.U X i j - m * inside e.U Y i j)]

theorem hessian (H : RMat) : gHessian (basisC e.U) e.d (toC H) = pair H (e.L H) := by
  rw [← pair_inside e.U,pair_sum,gHessian]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← toC_inside,toC_apply,Complex.normSq_ofReal,e.L_entry]
  ring

theorem hessian_skew (Z : RMat) :
    gHessian (basisC e.U) e.d (Complex.I • toC Z) = pair Z (e.L Z) := by
  rw [← e.hessian]
  simp only [gHessian,inFrame_smul,Matrix.smul_apply,smul_eq_mul,map_mul,Complex.normSq_I,one_mul]

end Axes

end Six

end StrongAdditivity
