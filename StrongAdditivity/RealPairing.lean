import StrongAdditivity.SymmetricAxes

/-! # The Frobenius pairing and the normalization on skew matrices -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

/-- Frobenius pairing. On skew matrices the paper uses half this value. -/
def pair (X Y : RMat) := (Xᵀ * Y).trace

theorem pair_sum (X Y : RMat) : pair X Y = ∑ i, ∑ j, X i j * Y i j := by
  simp only [pair,trace,diag_apply,mul_apply,transpose_apply]
  exact Finset.sum_comm

theorem pair_symm (X Y : RMat) : pair X Y = pair Y X := by
  simp only [pair_sum,mul_comm]

theorem pair_inside (U : OBasis) (X Y : RMat) :
    pair (inside U X) (inside U Y) = pair X Y := by
  rw [pair,← inside_transpose,← inside_mul,inside_trace,pair]

theorem pair_add (X Y Z : RMat) : pair X (Y+Z) = pair X Y + pair X Z := by
  rw [pair,Matrix.mul_add,trace_add,pair,pair]

theorem pair_smul (X Y : RMat) (r : ℝ) : pair X (r • Y) = r * pair X Y := by
  rw [pair,Matrix.mul_smul,trace_smul,smul_eq_mul,pair]

theorem pair_symmetric (h : Xᵀ = X) (Y : RMat) : pair X Y = (X*Y).trace := by
  rw [pair,h]

theorem skew_trace (h : Xᵀ = -X) (i) : X i i = 0 := by
  have he := congrArg (fun M : RMat => M i i) h
  change X i i = -X i i at he
  linarith

theorem skew_pair (hx : Xᵀ = -X) (hy : Yᵀ = -Y) :
    pair X Y = 2 * (X 0 1 * Y 0 1 + X 1 2 * Y 1 2 + X 2 0 * Y 2 0) := by
  have he (i j) : X j i * Y j i = X i j * Y i j := by
    rw [← Matrix.transpose_apply X,← Matrix.transpose_apply Y,hx,hy]
    simp
  simp only [pair_sum,Fin.sum_univ_three,skew_trace hx,zero_mul]
  rw [he 0 1,he 1 2,he 2 0]
  ring

end Six

end StrongAdditivity
