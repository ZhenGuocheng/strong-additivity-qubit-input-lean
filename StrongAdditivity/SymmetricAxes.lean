import StrongAdditivity.RealCoordinates

/-! # A real spectral frame for each positive Gram matrix -/

noncomputable section
namespace StrongAdditivity

namespace Six
open QIT Matrix Filter Topology MeasureTheory Set
open scoped ComplexOrder MatrixOrder

variable {A B H X Y D Z : RMat} {U : OBasis} {d : Fin 3 → ℝ}

structure Axes (A : RMat) where
  U : OBasis
  d : Fin 3 → ℝ
  diag : inside U A = diagonal d
  pos : ∀ i, 0 < d i

theorem axes_exist (h : A.PosDef) : Nonempty (Axes A) := by
  let V : OBasis := h.isHermitian.eigenvectorUnitary
  let d := h.isHermitian.eigenvalues
  have he : A = outside V (diagonal d) := by
    simpa [outside,V,d,Unitary.conjStarAlgAut_apply,Function.comp_def,
      Matrix.star_eq_conjTranspose] using h.isHermitian.spectral_theorem
  exact ⟨⟨V,d,(congrArg (inside V) he).trans (inside_outside _ _),h.eigenvalues_pos⟩⟩

namespace Axes
variable (e : Axes A)
include e

theorem symm : Aᵀ = A := by
  apply inside_inj e.U
  rw [inside_transpose,e.diag,Matrix.diagonal_transpose]

theorem spectral : inFrame (basisC e.U) (toC A) = realDiag e.d := c_frame e.diag

def logarithm (e : Axes A) : RMat :=
  outside e.U (diagonal (fun i => Real.log (e.d i)))

theorem log_symm : e.logarithmᵀ = e.logarithm := by
  apply inside_inj e.U
  rw [inside_transpose,logarithm,inside_outside,Matrix.diagonal_transpose]

theorem c_log : toC e.logarithm = cfc Real.log (toC A) := by
  have h := frame_cfc e.spectral Real.log
  rw [logarithm,toC_outside,toC_diag,← h,out_in_frame]

end Axes

end Six

end StrongAdditivity
