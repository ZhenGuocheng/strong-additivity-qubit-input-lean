import StrongAdditivity.SpectralDifference

/-! # Linearity and the integrated kernel as a spectral test -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {f g : GainMap I → ℝ} {F H : Average I}
variable {Y D T : I → CMatrix A} {p r l m R : ℝ} {S : GainMap I}

theorem spectral_add (Y D : I → CMatrix A) (f g : ℝ → ℝ) (S : GainMap I) :
    spectralGap Y D (fun z => f z + g z) S = spectralGap Y D f S + spectralGap Y D g S := by
  simp only [spectralGap,spectral,SVDBasis.moment_add,GainMap.delta_add]

theorem spectral_scale (Y D : I → CMatrix A) (f : ℝ → ℝ) (b : ℝ) (S : GainMap I) :
    spectralGap Y D (fun z => b * f z) S = b * spectralGap Y D f S := by
  simp only [spectralGap,spectral,SVDBasis.moment_scale,GainMap.delta_mul]

theorem spectral_kernel (Y D : I → CMatrix A) (R : ℝ) (S : GainMap I) :
    spectralGap Y D (fun z => ∫ t in (-R)..R, shiftKernel (z-t)) S =
      (∫ t in (-R)..R, S.profile Y D t) -
      2 * R * ip (combine S.K D) (S.rightLog Y D) := by
  unfold GainMap.profile
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((S.kernelGap_continuous Y D).intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,← two_mul,add_sub_cancel_left]
  unfold GainMap.kernelGap
  rw [S.delta_integral (kernelAverage_continuous _ _) (fun _ => kernelAverage_continuous _ _)]
  let w := fun z t : ℝ => shiftKernel (z-t)
  have hw (z) : Continuous (w z) := continuous_shiftKernel.comp (continuous_const.sub continuous_id)
  unfold spectralGap spectral kernelAverage
  simp only [SVDBasis.moment_integral _ _ hw,w]

def polynomial (R z : ℝ) := z^2/2 + R*z + fullOffset R

theorem spectral_polynomial (Y D : I → CMatrix A) (R : ℝ) (S : GainMap I) :
    spectralGap Y D (polynomial R) S =
      (2:ℝ)⁻¹ * spectralGap Y D (fun z => z^2) S + R * spectralGap Y D id S +
      fullOffset R * spectralGap Y D (fun _ => 1) S := by
  have he : polynomial R = fun z => ((2:ℝ)⁻¹ * z^2 + R * id z) + fullOffset R * 1 := by
    funext z
    simp only [polynomial,id_eq]
    ring
  rw [he,spectral_add,spectral_add,spectral_scale,spectral_scale,spectral_scale]

end StrongAdditivity.IntegralProbe
