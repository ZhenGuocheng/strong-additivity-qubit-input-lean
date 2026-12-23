import StrongAdditivity.SpectralTests
import StrongAdditivity.KernelLower

/-! # Integration over the relative scale and cancellation of the constant term -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {f g : GainMap I → ℝ} {F H : Average I}
variable {Y D T : I → CMatrix A} {p r l m R : ℝ} {S : GainMap I}

def kernelIntegral (R z : ℝ) := ∫ t in (-R)..R, shiftKernel (z-t)

namespace Directions
variable (h : Directions P Y D T r p) (hl : LogBounds P Y l m)
include h hl

theorem moment_tests :
    Test P (spectralGap Y D (fun _ => 1)) ∧ Test P (spectralGap Y D id) ∧
    Test P (spectralGap Y D (fun z => z^2)) := by
  have h₀ : Test P (spectralGap Y D (fun _ => 1)) :=
    (Test.const P 0).congr fun _ hs => (h.total_zero hs).symm
  have h₁ : Test P (spectralGap Y D id) :=
    (hl.residual_test D D).congr fun _ hs => (h.linear_spectral hs).symm
  have h₂ : Test P (spectralGap Y D (fun z => z^2)) :=
    ((hl.square_test D).add ((hl.residual_test D (omegaBlocks Y D)).scale 2)).congr
      fun _ hs => (h.quadratic_spectral hs).symm
  exact ⟨h₀,h₁,h₂⟩

theorem polynomial_test (R : ℝ) : Test P (spectralGap Y D (polynomial R)) := by
  obtain ⟨h₀,h₁,h₂⟩ := h.moment_tests hl
  exact (((h₂.scale (2:ℝ)⁻¹).add (h₁.scale R)).add (h₀.scale (fullOffset R))).congr
    (fun S _ => (spectral_polynomial Y D R S).symm)

theorem polynomial_moments (hf : Functional P F) (R : ℝ) :
    integralOmega F Y D (polynomial R) =
      integralOmega F Y D (fun z => z^2)/2 + R * integralOmega F Y D id := by
  obtain ⟨h₀,h₁,h₂⟩ := h.moment_tests hl
  have ht := (h₂.scale (2:ℝ)⁻¹).add (h₁.scale R)
  have he := hf.congr (h.polynomial_test hl R) (ht.add (h₀.scale (fullOffset R)))
    (fun S _ => spectral_polynomial Y D R S)
  rw [hf.add ht (h₀.scale _),hf.add (h₂.scale _) (h₁.scale _),hf.scale,hf.scale,hf.scale] at he
  have hz := h.omega_zero hf
  unfold integralOmega at hz ⊢
  rw [he,neg_eq_zero.mp hz]
  ring

theorem kernel_test :
    Test P (spectralGap Y D (kernelIntegral (fullWindow p))) := by
  have ht := h.expansion.area_test (fullWindow_nonneg h.pos h.small)
  exact (ht.sub ((hl.right_test D D).scale (2*fullWindow p))).congr
    fun S _ => (spectral_kernel Y D _ S).symm

theorem kernel_identity (hf : Functional P F) :
    integralOmega F Y D (kernelIntegral (fullWindow p)) =
      2 * fullWindow p * rightPair F Y D -
      F (fun S => ∫ t in (-fullWindow p)..fullWindow p, S.profile Y D t) := by
  have ht := h.expansion.area_test (fullWindow_nonneg h.pos h.small)
  have hu := (hl.right_test D D).scale (2*fullWindow p)
  have he := hf.congr (h.kernel_test hl) (ht.sub hu) fun S _ => spectral_kernel Y D _ S
  rw [integralOmega,he,hf.sub ht hu,hf.scale,neg_sub]
  rfl

end Directions

end StrongAdditivity.IntegralProbe
