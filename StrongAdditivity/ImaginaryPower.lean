import StrongAdditivity.FrequencyScalar
import StrongAdditivity.CfcIntertwine
import StrongAdditivity.Polar

/-! # Spectral phases at arbitrary rank -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

def factor (t x : ℝ) : ℂ := wave t (Real.log x)

/-- Imaginary powers have value one at zero. -/
def unitPhase (X : CMatrix A) (t : ℝ) :=
  cfc (fun x => (factor t x).re) X + Complex.I • cfc (fun x => (factor t x).im) X

@[simp] theorem factor_zero (t : ℝ) : factor t 0 = 1 := by simp [factor,wave]

theorem phase_diag {d : A → ℝ} (hx : inFrame U X = realDiag d) (t : ℝ) :
    inFrame U (unitPhase X t) = diagonal (fun i => factor t (d i)) := by
  rw [unitPhase,inFrame_add,inFrame_smul,frame_cfc hx,frame_cfc hx]
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,realDiag,diagonal_apply_eq]
    rw [mul_comm Complex.I,Complex.re_add_im]
  simp [realDiag,h]

theorem phase_intertwines {Y : CMatrix B} {M : Matrix A B ℂ}
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (he : X * M = M * Y) (t : ℝ) :
    unitPhase X t * M = M * unitPhase Y t := by
  rw [unitPhase,unitPhase,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    cfc_intertwines hx hy he,cfc_intertwines hx hy he]

theorem phase_unit (hx : X.IsHermitian) (t : ℝ) :
    (unitPhase X t)ᴴ * unitPhase X t = 1 ∧ unitPhase X t * (unitPhase X t)ᴴ = 1 := by
  have h₁ (x : ℝ) : star (factor t x) * factor t x = 1 := by
    rw [factor,star_wave,← wave_add,neg_add_cancel,wave_zero]
  have h₂ (x : ℝ) : factor t x * star (factor t x) = 1 := by rw [mul_comm,h₁]
  constructor <;> apply inFrame_inj hx.eigenvectorUnitary <;>
    rw [inFrame_mul,inFrame_adjoint,phase_diag (hermitian_frame hx),inFrame_one,
      Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
  · simp
    funext i
    exact h₁ _
  · simp
    funext i
    exact h₂ _

theorem phase_gram (M : Matrix A B ℂ) (t : ℝ) :
    unitPhase (M*Mᴴ) t * M = M * unitPhase (Mᴴ*M) t :=
  phase_intertwines (posSemidef_self_mul_conjTranspose _).isHermitian
    (posSemidef_conjTranspose_mul_self _).isHermitian (Matrix.mul_assoc _ _ _) t

theorem complex_left {d : A → ℂ} (V : BasisU B)
    (hx : inFrame U X = diagonal d) (M : Matrix A B ℂ) (i : A) (j : B) :
    between U V (X*M) i j = d i * between U V M i j := by
  rw [between_mul U U,show between U U X = diagonal d from hx,Matrix.diagonal_mul]

theorem complex_right {d : B → ℂ} {Y : CMatrix B} (U : BasisU A)
    (hy : inFrame V Y = diagonal d) (M : Matrix A B ℂ) (i : A) (j : B) :
    between U V (M*Y) i j = between U V M i j * d j := by
  rw [between_mul U V,show between V V Y = diagonal d from hy,Matrix.mul_diagonal]

end StrongAdditivity.Imaginary
