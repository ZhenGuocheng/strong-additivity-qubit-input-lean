import StrongAdditivity.LogSize
import StrongAdditivity.MaskNorm

/-! # An exponential path with a uniform norm bound -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {L : CMatrix A} {r t : ℝ}

def scaledExp (L : CMatrix A) (t : ℝ) := cfc (fun z : ℝ => Real.exp (t*z/2)) L

theorem scaledExp_diag {U : BasisU A} {d : A → ℝ} (he : inFrame U L = realDiag d) (t : ℝ) :
    inFrame U (scaledExp L t) = realDiag (fun i => Real.exp (t*d i/2)) :=
  frame_cfc he _

theorem scaledExp_zero (hl : L.IsHermitian) : scaledExp L 0 = 1 := by
  apply inFrame_inj hl.eigenvectorUnitary
  rw [scaledExp_diag (hermitian_frame hl),inFrame_one]
  simp [realDiag]

theorem scaledExp_herm (L : CMatrix A) (t : ℝ) : (scaledExp L t).IsHermitian :=
  IsSelfAdjoint.cfc

theorem scaledExp_comm (hl : L.IsHermitian) (t : ℝ) :
    L * scaledExp L t = scaledExp L t * L := by
  apply inFrame_inj hl.eigenvectorUnitary
  rw [inFrame_mul,inFrame_mul,scaledExp_diag (hermitian_frame hl),hermitian_frame hl,
    realDiag_mul,realDiag_mul]
  congr 1
  funext i
  exact mul_comm _ _

theorem scaledExp_bound (hl : L.IsHermitian) (hr : 0 < r) (hr' : r ≤ 1)
    (h : ‖L‖ ≤ -Real.log r) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖scaledExp L t‖ ≤ r⁻¹ := by
  rw [← norm_inFrame hl.eigenvectorUnitary,scaledExp_diag (hermitian_frame hl)]
  apply realDiag_norm (inv_nonneg.mpr hr.le)
  intro i
  rw [abs_of_pos (Real.exp_pos _),← Real.exp_log (inv_pos.mpr hr),Real.log_inv,
    Real.exp_le_exp]
  have hh := (abs_le.mp (abs_eig_le hl h i)).2
  have hp := neg_nonneg.mpr (Real.log_nonpos hr.le hr')
  linarith only [mul_le_mul_of_nonneg_left hh ht.1,
    mul_le_mul_of_nonneg_right ht.2 hp,hp]

end StrongAdditivity
