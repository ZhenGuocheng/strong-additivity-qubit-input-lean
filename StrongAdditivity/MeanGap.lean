import StrongAdditivity.MeanSolver

/-! # The spectral estimate for the commutator AH − HA -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

theorem pair_sub (X Y Z : RMat) : pair X (Y-Z) = pair X Y - pair X Z := by
  rw [pair,Matrix.mul_sub,trace_sub,pair,pair]

theorem pair_balance (A : RMat) (hh : Hᵀ = H) :
    pair H (H*A) = pair H (A*H) := by
  rw [pair,pair,hh,Matrix.trace_mul_comm H (H*A),Matrix.mul_assoc]

theorem comm_skew (ha : Aᵀ = A) (hh : Hᵀ = H) : (A*H-H*A)ᵀ = -(A*H-H*A) := by
  rw [Matrix.transpose_sub,Matrix.transpose_mul,Matrix.transpose_mul,ha,hh,neg_sub]

namespace Axes
variable (e : Axes A)

theorem gap_form (H : RMat) :
    pair H (A*H + H*A - (2:ℝ) • e.omega H) ≤
      pair (A*H-H*A) (e.solve (A*H-H*A)) := by
  rw [← pair_inside e.U H,← pair_inside e.U (A*H-H*A),pair_sum,pair_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [e.solve_entry]
  simp only [inside_sub,inside_add,inside_mul,e.diag,Matrix.add_apply,Matrix.sub_apply,
    inside_smul,Matrix.smul_apply,smul_eq_mul,Matrix.diagonal_mul,Matrix.mul_diagonal,
    e.omega_entry]
  have hm := mul_le_mul_of_nonneg_right (mean_gap (e.pos i) (e.pos j))
    (sq_nonneg (inside e.U H i j))
  rw [mean_swap (e.d j)]
  convert hm using 1 <;> ring

/-- Equation (logmean) with the full Frobenius pairing on skew matrices. -/
theorem logmean (hh : Hᵀ = H) :
    2 * (pair H (A*H) - pair H (e.omega H)) ≤
      pair (A*H-H*A) (e.solve (A*H-H*A)) := by
  have h := e.gap_form H
  rw [pair_sub,pair_add,pair_smul,pair_balance A hh] at h
  linarith only [h]

end Axes

end Six

end StrongAdditivity
