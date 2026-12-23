import StrongAdditivity.SymmetricAxes

/-! # The spectral resolvent and cofactor identity -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

namespace Axes
variable (e : Axes A)

def R (e : Axes A) (t : ℝ) : RMat :=
  outside e.U (diagonal (fun i => (t + e.d i)⁻¹))

theorem R_entry (t : ℝ) :
    inside e.U (e.R t) = diagonal (fun i => (t + e.d i)⁻¹) := by rw [R,inside_outside]

theorem shift_diag (t : ℝ) :
    inside e.U (A + t • (1 : RMat)) = diagonal (fun i => t + e.d i) := by
  have h : inside e.U 1 = 1 := toC_injective (by simp)
  rw [inside_add,e.diag,inside_smul,h]
  ext i j
  by_cases he : i = j <;> simp [he,add_comm]

theorem mul_R {t : ℝ} (ht : 0 ≤ t) : (A + t • (1 : RMat)) * e.R t = 1 := by
  have h : inside e.U 1 = 1 := toC_injective (by simp)
  apply inside_inj e.U
  rw [inside_mul,e.R_entry,e.shift_diag,Matrix.diagonal_mul_diagonal,h]
  ext i j
  have hi := add_pos_of_nonneg_of_pos ht (e.pos i)
  by_cases he : i = j
  · subst j; simp [hi.ne']
  · simp [he]

theorem R_cofactor {t : ℝ} (ht : 0 ≤ t) :
    (A+t • (1 : RMat)).det • e.R t = adjugate (A+t • (1 : RMat)) := by
  let X := A + t • (1 : RMat)
  calc
    _ = adjugate X * X * e.R t := by rw [adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
    _ = _ := by rw [Matrix.mul_assoc,show X * e.R t = 1 from e.mul_R ht,Matrix.mul_one]

end Axes

end Six

end StrongAdditivity
