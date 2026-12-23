import StrongAdditivity.MeanOperators

/-! # The positive inverse used for the commutator -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

namespace Axes
variable (e : Axes A)

/-- Spectral solution of (T + 2Ω)Y = Z, where T(Y) = AY + YA. -/
def solve (e : Axes A) (Z : RMat) : RMat :=
  outside e.U (Matrix.of fun i j => inside e.U Z i j /
    (e.d i + e.d j + 2 * meanLog (e.d j) (e.d i)))

theorem solve_entry (Z : RMat) (i j) :
    inside e.U (e.solve Z) i j = inside e.U Z i j /
      (e.d i + e.d j + 2 * meanLog (e.d j) (e.d i)) := by
  rw [solve,inside_outside,Matrix.of_apply]

theorem solve_skew (h : Zᵀ = -Z) : (e.solve Z)ᵀ = -e.solve Z := by
  apply inside_inj e.U
  ext i j
  have hz : (inside e.U Z)ᵀ = -inside e.U Z := by rw [← inside_transpose,h,inside_neg]
  rw [inside_transpose,Matrix.transpose_apply,inside_neg,Matrix.neg_apply,e.solve_entry,
    e.solve_entry,← Matrix.transpose_apply (inside e.U Z) i j,hz,Matrix.neg_apply,neg_div,
    add_comm (e.d j) (e.d i),mean_swap]

theorem solve_eq (Z : RMat) :
    A * e.solve Z + e.solve Z * A + (2:ℝ) • e.omega (e.solve Z) = Z := by
  apply inside_inj e.U
  ext i j
  simp only [inside_add,inside_mul,e.diag,Matrix.add_apply,Matrix.diagonal_mul,
    Matrix.mul_diagonal,inside_smul,Matrix.smul_apply,smul_eq_mul,e.omega_entry,e.solve_entry]
  have hp := e.pos i
  have hq := e.pos j
  have hm := mean_pos hq hp
  field_simp

theorem solve_nonneg (Z : RMat) : 0 ≤ pair Z (e.solve Z) := by
  rw [← pair_inside e.U,pair_sum]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rw [e.solve_entry,← mul_div_assoc,← sq]
  have hp := e.pos i
  have hq := e.pos j
  have hm := mean_pos hq hp
  positivity

end Axes

end Six

end StrongAdditivity
