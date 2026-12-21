import StrongAdditivity.KernelIntegral
import StrongAdditivity.FrequencyMoment

/-! # Integrating against finite spectral distributions -/

noncomputable section
namespace StrongAdditivity.SVDBasis
open QIT Matrix MeasureTheory
open scoped MatrixOrder ComplexOrder

variable {D F : Type} [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]
    {V Z : Matrix D F ℂ} {r R : ℝ} (s : SVDBasis V)

theorem moment_bound (Z : Matrix D F ℂ) {f g u : ℝ → ℝ} (h : ∀ z, |f z - g z| ≤ u z) :
    |s.moment Z f - s.moment Z g| ≤ s.moment Z u := by
  simp only [moment,← Finset.sum_sub_distrib,← sub_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (Complex.normSq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (h _) (Complex.normSq_nonneg _)

theorem moment_continuous (Z : Matrix D F ℂ) {f : ℝ → ℝ → ℝ} (hc : ∀ z, Continuous (f z)) :
    Continuous (fun t => s.moment Z (fun z => f z t)) := by
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (hc _).mul continuous_const

theorem moment_integral (Z : Matrix D F ℂ) {f : ℝ → ℝ → ℝ} (hc : ∀ z, Continuous (f z)) (a b : ℝ) :
    (∫ t in a..b, s.moment Z (fun z => f z t)) = s.moment Z (fun z => ∫ t in a..b, f z t) := by
  unfold moment
  rw [intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_mul_const]
    exact fun j _ => ((hc _).mul continuous_const).intervalIntegrable _ _
  exact fun i _ => (continuous_finsetSum _ fun j _ =>
    (hc _).mul continuous_const).intervalIntegrable _ _

theorem kernel_moment_integral (hg : RelativeGram V Z r) (hr : 0 < r) (hR : 0 ≤ R) :
    |(∫ t in (-R)..R, s.moment Z fun z => shiftKernel (z-t)) -
      (hsSq (logDiff V Z)/2 + R * ip Z (logDiff V Z) + kernelOffset R * hsSq Z)| ≤
      24 * Real.exp (-(R/2)) * r * hsSq V := by
  rw [s.moment_integral Z (f := fun z t => shiftKernel (z-t))
    (fun z => continuous_shiftKernel.comp (continuous_const.sub continuous_id))]
  have hh := s.moment_bound Z (kernel_integral hR)
  have he : (fun z : ℝ => z^2/2) = fun z : ℝ => (1/2) * z^2 :=
    funext fun z => by ring
  rw [s.moment_add,s.moment_add,he,s.moment_scale,s.moment_second hg,
    s.moment_scale,s.moment_const hg,s.moment_scale] at hh
  have h₁ : s.moment Z (fun z => z) = ip Z (logDiff V Z) := s.moment_first hg
  rw [h₁,show (1:ℝ)/2 * hsSq (logDiff V Z) = hsSq (logDiff V Z)/2 by ring] at hh
  exact hh.trans ((mul_le_mul_of_nonneg_left (s.moment_abs_exp hg hr) (by positivity)).trans_eq
    (by ring))

end StrongAdditivity.SVDBasis
