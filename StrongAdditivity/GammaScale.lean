import StrongAdditivity.RatioBound
import StrongAdditivity.CfcIntertwine
import StrongAdditivity.LogShift

/-! # Scaling and adjoints of the logarithmic gradient at every rank -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

theorem gamma_adjoint (M : Matrix A B ℂ) : gamma Mᴴ = (gamma M)ᴴ := by
  have h : (cfc Real.log (M*Mᴴ)).IsHermitian :=
    IsSelfAdjoint.cfc
  rw [gamma,gamma,conjTranspose_mul,h.eq,gram_intertwines Mᴴ,
    conjTranspose_conjTranspose]

theorem scale_log {x : A → ℝ} (hx : inFrame U X = realDiag x)
    (M : Matrix A B ℂ) (hm : M*Mᴴ ≤ X) (hs : 0 < s) :
    cfc Real.log (s • X) * M = Real.log s • M + cfc Real.log X * M := by
  have he : inFrame U (s • X) = realDiag (fun i => s*x i) := by
    rw [inFrame_smul,hx]
    ext i j
    by_cases h : i = j <;> simp [realDiag,h,Complex.real_smul]
  apply between_inj U (1 : BasisU B)
  have ha (N : Matrix A B ℂ) (r : ℝ) : between U 1 (r • M + N) =
      r • between U 1 M + between U 1 N := by
    simp only [between,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul]
  ext i j
  rw [ha,Matrix.add_apply,Matrix.smul_apply,Complex.real_smul,
    between_left _ (frame_cfc hx Real.log),between_left _ (frame_cfc he Real.log)]
  by_cases hz : x i = 0
  · rw [left_support hx hm _ hz j]
    simp
  rw [Real.log_mul hs.ne' hz,Complex.ofReal_add,add_mul]

theorem gamma_scale (M : Matrix A B ℂ) (hs : 0 < s) :
    gamma (s • M) = s • (Real.log (s^2) • M + gamma M) := by
  have hx := (posSemidef_self_mul_conjTranspose M).isHermitian
  rw [gamma,conjTranspose_smul,star_trivial,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_smul,
    smul_smul,← sq,scale_log (hermitian_frame hx) M le_rfl (sq_pos_of_pos hs),gamma]

end StrongAdditivity.Imaginary
