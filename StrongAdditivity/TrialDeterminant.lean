import StrongAdditivity.TrialComplement
import StrongAdditivity.LogDeterminant
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The exact determinant ratio in the two-copy variation -/

noncomputable section
namespace StrongAdditivity.Shear
open QIT Matrix
open MeasureTheory Filter Topology Set
open scoped ComplexOrder MatrixOrder

variable {A : Type} [Fintype A] [DecidableEq A] {Z X Y : CMatrix A}
    {d : A → ℝ} {x y s t r b h z : ℝ}

theorem det_factor (d : A → ℝ) (Z : CMatrix A) (b h : ℝ) (hz : 0 < z) :
    (gram d Z b h + z • 1).det =
      (base d b z).det * (lower d Z b h z).det := by
  let : Invertible (base d b z) :=
    ⟨invRoot d b z * invRoot d b z,inv_base d b hz,base_inv d b hz⟩
  rw [shifted_gram,Matrix.det_fromBlocks₂₂]
  rfl

theorem det_lower (d : A → ℝ) (Z : CMatrix A) (b h : ℝ) (hz : 0 < z) :
    (lower d Z b h z).det = (base d 1 z).det *
      (1 + h^2 • (resolvent d Z b z * (resolvent d Z b z)ᴴ)).det := by
  have he := congrArg Matrix.det (inv_base_inv d 1 hz)
  rw [Matrix.det_mul,Matrix.det_mul,Matrix.det_one] at he
  rw [← normalized_complement d Z b h hz,Matrix.det_mul,Matrix.det_mul]
  linear_combination - (lower d Z b h z).det * he

theorem trial_det (d : A → ℝ) (Z : CMatrix A) (b h : ℝ) (hz : 0 < z) :
    (gram d Z b h + z • 1).det = (gram d Z b 0 + z • 1).det *
      (1+h^2 • (resolvent d Z b z * (resolvent d Z b z)ᴴ)).det := by
  rw [det_factor d Z b h hz,det_factor d Z b 0 hz,det_lower d Z b h hz,
    complement d Z b 0 hz,zero_pow (by decide : 2 ≠ 0),zero_smul,add_zero,mul_assoc]

theorem det_real (hx : X.IsHermitian) : X.det = (X.det.re:ℂ) := by
  rw [← Six.det_basis hx.eigenvectorUnitary X,hermitian_frame hx,realDiag,det_diagonal,
    ← Complex.ofReal_prod,Complex.ofReal_re]

theorem trial_log (d : A → ℝ) (Z : CMatrix A) (b h : ℝ) (hz : 0 < z) :
    Real.log (gram d Z b h + z • 1).det.re - Real.log (gram d Z b 0 + z • 1).det.re =
      Real.log (1+h^2 • (resolvent d Z b z * (resolvent d Z b z)ᴴ)).det.re := by
  let J := resolvent d Z b z
  have hp := smul_nonneg (sq_nonneg h) (posSemidef_self_mul_conjTranspose J).nonneg
  have hh := Six.det_shift_pos hp one_pos
  rw [one_smul,add_comm] at hh
  have hr := det_real (nonneg_iff_posSemidef.mp (add_nonneg zero_le_one hp)).isHermitian
  rw [trial_det d Z b h hz,hr,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,Real.log_mul (Six.det_shift_pos (gram_pos d Z b 0) hz).ne' hh.ne']
  ring

end StrongAdditivity.Shear
