import StrongAdditivity.SpectralIntegral
import StrongAdditivity.FourierWeights

/-! # Entrywise Fourier identity for the shifted kernels at fixed frequency -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Harmonic Frequency Regulation.Samples Set
open scoped Matrix.Norms.Frobenius HSIntegration
variable {A : Type} [Fintype A] [DecidableEq A] {x y V T S : CMatrix A}
    {m : LinkKind} {D t b : ℝ} {f : ℝ → ℝ} {w : ℝ → ℂ}

def linkFlow (x y V : CMatrix A) (t : ℝ) :=
  power (x*xᴴ) t * V * power (y*yᴴ) (-t)

theorem eig_flow (x : CMatrix A) (t : ℝ) :
    between (eigU x) (eigU x) (power (x*xᴴ) t) =
      diagonal (fun i => wave t (Real.log (eigD x i))) :=
  flow_diag (frame_cfc (eig_frame x) Real.log) t

theorem flow_entry (x y V : CMatrix A) (t : ℝ) (a d : A) :
    between (eigU x) (eigU y) (linkFlow x y V t) a d =
      wave t (logGap x y a d) * between (eigU x) (eigU y) V a d := by
  rw [linkFlow,between_mul _ (eigU y),between_mul _ (eigU x),eig_flow,eig_flow,
    Matrix.mul_diagonal,Matrix.diagonal_mul,logGap,sub_eq_add_neg,wave_sum]
  have he (a : ℝ) : wave t (-a) = wave (-t) a := by simp [wave]
  rw [he,mul_right_comm]

theorem spectral_full (hi : Integrable (fun c => wave (-t) c • spectralShift x y V f c)) :
    spectralIntegral x y V f (wave (-t)) = transform f t • linkFlow x y V t := by
  apply between_inj (eigU x) (eigU y)
  ext a d
  have he (M : CMatrix A) :
      between (eigU x) (eigU y) (transform f t • M) =
        transform f t • between (eigU x) (eigU y) M := by
    simp only [between,Matrix.mul_smul,Matrix.smul_mul]
  rw [spectral_entry hi,translate_transform,he,Matrix.smul_apply,smul_eq_mul,flow_entry]
  ring

theorem testKernel_cont (m : LinkKind) : Continuous (testKernel m) := by
  cases m
  · exact continuous_shiftKernel
  · exact psi_cont

theorem cutoff_move (hd : 1 ≤ D) (m : LinkKind) (x y V : CMatrix A) (t : ℝ) :
    spectralIntegral x y V (testKernel m) (fourierWeight m D t) =
      spectralIntegral x y V (outputKernel m) (testWave D t) := by
  have he := spectral_support (testKernel_cont m) (weight_cont m D t)
    (supported_compact (D := D) (weight_vanish hd m t)) x y V
  have hf := spectral_support (output_cont m) (testWave_cont D t)
    (supported_compact (D := D) (fun _ h => (testWave_support hd t h).1)) x y V
  apply between_inj (eigU x) (eigU y)
  ext a d
  rw [spectral_entry he,spectral_entry hf,weight_move hd]

end StrongAdditivity.IntegralProbe
