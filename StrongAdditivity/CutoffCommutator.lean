import StrongAdditivity.TranslatedFlow
import StrongAdditivity.KernelError
import StrongAdditivity.WindowCS

/-! # Bounding the commutator of the cutoff integral by the derivative estimate -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Harmonic Frequency Regulation.Samples Set
open scoped Matrix.Norms.Frobenius HSIntegration
variable {A : Type} [Fintype A] [DecidableEq A] {x y V T S : CMatrix A}
    {m : LinkKind} {D t b : ℝ} {f : ℝ → ℝ} {w : ℝ → ℂ}

omit [DecidableEq A] in
theorem norm_window {F : ℝ → CMatrix A} {g : ℝ → ℝ} {K : ℝ} (hc : Continuous g)
    (hz : ∀ x, D < |x| → F x = 0) (hm : ∀ x, HS (F x) ≤ K * g x) :
    HS (∫ x, F x) ≤ K * windowInt D g := by
  have he : (∫ x in Icc (-D) D, F x) = ∫ x, F x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => hz x (lt_of_not_ge (fun h => hx (abs_le.mp h))))
  rw [← he,integral_Icc_eq_integral_Ioc,windowInt,← integral_const_mul]
  exact norm_integral_le_of_norm_le (hc.integrableOn_Ioc.integrable.const_mul K)
    (Eventually.of_forall hm)

def cutoffFlow (m : LinkKind) (x y : CMatrix A) (D t : ℝ) :=
  spectralIntegral x y (linkV m x y) (outputKernel m) (testWave D t)

theorem cutoff_bound {K : ℝ} (hd : 1 ≤ D) (m : LinkKind)
    (x y T S : CMatrix A) (hk : ∀ c, ‖fourierWeight m D t c‖ ≤ K) :
    linkError T S y (cutoffFlow m x y D t) ≤
      K * windowInt D (derivativeError m x y T S) := by
  have hi := spectral_support (testKernel_cont m) (weight_cont m D t)
    (supported_compact (D := D) (weight_vanish hd m t)) x y (linkV m x y)
  rw [cutoffFlow,← cutoff_move hd,linkError,bracket_integral hi]
  apply norm_window (derivative_error_cont m x y T S)
  · intro c hc
    rw [weight_vanish hd m t c hc,zero_smul]
  intro c
  rw [HS_smul_complex]
  exact mul_le_mul_of_nonneg_right (hk c) (HS_nonneg _)

end StrongAdditivity.IntegralProbe
