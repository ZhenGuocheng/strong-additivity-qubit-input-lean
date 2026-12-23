import StrongAdditivity.FrequencyScalar
import StrongAdditivity.Polar
import StrongAdditivity.TraceOrder
import StrongAdditivity.SpectralSum

/-! # Compression by the spectral pseudoinverse -/

noncomputable section
namespace StrongAdditivity.Imaginary
open QIT Matrix
open Frequency Filter Topology
open scoped ComplexOrder MatrixOrder

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {X Y : CMatrix A} {U : BasisU A} {V : BasisU B} {s t r : ℝ}

def pinv (X : CMatrix A) := cfc (fun x : ℝ => x⁻¹) X

theorem pinv_herm (hx : X.IsHermitian) : (pinv X).IsHermitian := by
  apply inFrame_inj hx.eigenvectorUnitary
  rw [inFrame_adjoint,pinv,frame_cfc (hermitian_frame hx),realDiag_adjoint]

theorem pinv_mul (hx : X.IsHermitian) : pinv X * X * pinv X = pinv X := by
  apply inFrame_inj hx.eigenvectorUnitary
  rw [inFrame_mul,inFrame_mul,pinv,frame_cfc (hermitian_frame hx),
    hermitian_frame hx,realDiag_mul,realDiag_mul]
  congr 1
  funext i
  by_cases hz : hx.eigenvalues i = 0
  · simp [hz]
  rw [inv_mul_cancel₀ hz,one_mul]

theorem le_one_of_sq (hx : X.IsHermitian) (hs : X*X ≤ X) : X ≤ 1 := by
  have h := (posSemidef_self_mul_conjTranspose (1-X)).nonneg
  rw [conjTranspose_sub,hx.eq,conjTranspose_one,Matrix.sub_mul,Matrix.one_mul,
    Matrix.mul_sub,Matrix.mul_one] at h
  exact sub_nonneg.mp (le_trans h (sub_le_self _ (sub_nonneg.mpr hs)))

theorem pinv_bound {M : Matrix B A ℂ} (hx : X.IsHermitian) (hm : Mᴴ*M ≤ X) :
    M * pinv X * Mᴴ ≤ 1 := by
  have hh : (M * pinv X * Mᴴ).IsHermitian := by
    rw [Matrix.IsHermitian,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,
      (pinv_herm hx).eq,Matrix.mul_assoc]
  apply le_one_of_sq hh
  have hu := conj_mono' hm (pinv X)
  rw [(pinv_herm hx).eq,pinv_mul hx] at hu
  simpa only [Matrix.mul_assoc] using conj_mono' hu M

theorem trace_pinv {Y : CMatrix B} (hx : 0 ≤ X) (hy : Y.IsHermitian)
    {M : Matrix A B ℂ} (hm : Mᴴ*M ≤ Y) :
    trPair X (M*pinv Y*Mᴴ) ≤ X.trace.re := by
  simpa [trPair] using trPair_mono hx (pinv_bound hy hm)

end StrongAdditivity.Imaginary
