import StrongAdditivity.MixedFrame
import StrongAdditivity.ThinFactor

/-! # Spectral calculus on invariant rectangular subspaces -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT
open scoped MatrixOrder ComplexOrder

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

theorem between_inj (U : BasisU A) (V : BasisU B) : Function.Injective (between U V) := by
  have h : Function.LeftInverse
      (fun Z => (U : CMatrix A) * Z * star (V : CMatrix B)) (between U V) := by
    intro Z
    simp only [between,Matrix.mul_assoc]
    rw [V.2.2,Matrix.mul_one,← Matrix.mul_assoc,U.2.2,Matrix.one_mul]
  exact h.injective

theorem cfc_intertwines {X : CMatrix A} {Y : CMatrix B} {M : Matrix A B ℂ}
    (hx : X.IsHermitian) (hy : Y.IsHermitian) (he : X * M = M * Y) (f : ℝ → ℝ) :
    cfc f X * M = M * cfc f Y := by
  let U := hx.eigenvectorUnitary
  let V := hy.eigenvectorUnitary
  apply between_inj U V
  ext i j
  have h := congrArg (fun Z => between U V Z i j) he
  rw [between_left V (hermitian_frame hx),between_right U (hermitian_frame hy),mul_comm] at h
  rw [between_left V (frame_cfc (hermitian_frame hx) f),
    between_right U (frame_cfc (hermitian_frame hy) f),mul_comm]
  by_cases h₀ : between U V M i j = 0
  · rw [h₀,zero_mul,zero_mul]
  have hl := Complex.ofReal_injective (mul_left_cancel₀ h₀ h)
  rw [hl]

theorem identity_frame (X : CMatrix A) : inFrame 1 X = X := by
  simp [inFrame]

theorem cfc_realDiag (d : A → ℝ) (f : ℝ → ℝ) :
    cfc f (realDiag d) = realDiag (fun i => f (d i)) := by
  simpa only [identity_frame] using frame_cfc (identity_frame (realDiag d)) f

theorem gram_intertwines (V : Matrix A B ℂ) (f : ℝ → ℝ) :
    cfc f (V * Vᴴ) * V = V * cfc f (Vᴴ * V) :=
  cfc_intertwines (posSemidef_self_mul_conjTranspose _).isHermitian
    (posSemidef_conjTranspose_mul_self _).isHermitian (Matrix.mul_assoc _ _ _) f

end StrongAdditivity
