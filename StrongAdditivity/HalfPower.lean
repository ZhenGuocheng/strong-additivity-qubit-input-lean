import StrongAdditivity.ScaledExp
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! # Half powers of positive definite matrices along an exponential path -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {X : CMatrix A} {r : ℝ}

def halfPower (X : CMatrix A) (t : ℝ) := scaledExp (cfc Real.log X) t

theorem halfPower_zero (X : CMatrix A) : halfPower X 0 = 1 :=
  scaledExp_zero IsSelfAdjoint.cfc

theorem halfPower_eq (hx : X.PosDef) (t : ℝ) : halfPower X t = X ^ (t/2) := by
  apply inFrame_inj hx.isHermitian.eigenvectorUnitary
  have he := hermitian_frame hx.isHermitian
  rw [halfPower,scaledExp_diag (frame_cfc he Real.log),CFC.rpow_eq_cfc_real hx.posSemidef.nonneg,
    frame_cfc he]
  congr 1
  funext i
  rw [Real.rpow_def_of_pos (hx.eigenvalues_pos i)]
  congr 1
  ring

theorem halfPower_one (hx : X.PosDef) : halfPower X 1 = CFC.sqrt X := by
  rw [halfPower_eq hx,CFC.sqrt_eq_rpow]

theorem halfPower_gram (hx : X.PosDef) (t : ℝ) :
    halfPower X t * (halfPower X t)ᴴ = X ^ t := by
  have hu : (halfPower X t).IsHermitian := scaledExp_herm _ _
  rw [hu.eq]
  apply inFrame_inj hx.isHermitian.eigenvectorUnitary
  have he := hermitian_frame hx.isHermitian
  rw [inFrame_mul,halfPower,scaledExp_diag (frame_cfc he Real.log),realDiag_mul,
    CFC.rpow_eq_cfc_real hx.posSemidef.nonneg,frame_cfc he]
  congr 1
  funext i
  rw [← Real.exp_add,add_halves,Real.rpow_def_of_pos (hx.eigenvalues_pos i),mul_comm]

theorem halfPower_diag (hx : X.PosDef) (t : ℝ) :
    inFrame hx.isHermitian.eigenvectorUnitary (halfPower X t) =
      realDiag (fun i => (√(hx.isHermitian.eigenvalues i))^t) := by
  rw [halfPower,scaledExp_diag (frame_cfc (hermitian_frame hx.isHermitian) Real.log)]
  congr 1
  funext i
  rw [Real.rpow_def_of_pos (Real.sqrt_pos.mpr (hx.eigenvalues_pos i)),
    Real.log_sqrt (hx.eigenvalues_pos i).le]
  congr 1
  ring

theorem matrix_smul_rpow (hx : X.PosDef) (hr : 0 < r) (t : ℝ) :
    (r • X) ^ t = r ^ t • X ^ t := by
  apply inFrame_inj hx.isHermitian.eigenvectorUnitary
  have he := hermitian_frame hx.isHermitian
  have hs := inFrame_smul hx.isHermitian.eigenvectorUnitary X r
  rw [he,realDiag_smul] at hs
  rw [CFC.rpow_eq_cfc_real (hx.smul hr).posSemidef.nonneg,frame_cfc hs,inFrame_smul,
    CFC.rpow_eq_cfc_real hx.posSemidef.nonneg,frame_cfc he,realDiag_smul]
  congr 1
  exact funext fun i => Real.mul_rpow hr.le (hx.eigenvalues_pos i).le

end StrongAdditivity
