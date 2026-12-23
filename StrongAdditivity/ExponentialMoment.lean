import StrongAdditivity.SpectralDifference

/-! # The exponential half-moment bound for the signed spectral difference -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {f g : GainMap I → ℝ} {F H : Average I}
variable {Y D T : I → CMatrix A} {p r l m R : ℝ} {S : GainMap I}

theorem spectral_bound {X L : Type} [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    (V Z : Matrix X L ℂ) {c : ℝ} (f g : ℝ → ℝ)
    (hb : ∀ z, |f z - g z| ≤ c * SVDBasis.halfWeight z) :
    |spectral V Z f - spectral V Z g| ≤ c * spectral V Z SVDBasis.halfWeight := by
  unfold spectral
  rw [← SVDBasis.moment_scale]
  exact SVDBasis.moment_bound _ _ hb

namespace Directions
variable (h : Directions P Y D T r p)
include h

theorem half_exponential {c : ℝ} (hc : 0 ≤ c) (f g : ℝ → ℝ)
    (hb : ∀ z, |f z - g z| ≤ c * SVDBasis.halfWeight z)
    (hs : P S) :
    |spectralGap Y D f S - spectralGap Y D g S| ≤
      c * (2*(Fintype.card I : ℝ)+28*r) := by
  obtain ⟨Z,hz⟩ := h.fit S hs
  have hr := h.regular
  have ht := (hz.cutoff_profile (h.weak S hs) hr h.pos h.small h.mass h.close).1
  have hp : |spectral (combine S.K Y) (combine S.K D) f -
      spectral (combine S.K Y) (combine S.K D) g| ≤ c * (2*(Fintype.card I : ℝ)+24*r) :=
    (spectral_bound _ _ f g hb).trans (mul_le_mul_of_nonneg_left ht hc)
  have hi (i) : |spectral (Y i) (D i) f - spectral (Y i) (D i) g| ≤ c * (2*r) * hsSq (Y i) := by
    rw [mul_assoc c]
    exact (spectral_bound _ _ f g hb).trans (mul_le_mul_of_nonneg_left
      ((Classical.choice (svd_exists (Y i))).half_regular (hz.d i) hr) hc)
  unfold spectralGap
  rw [← S.delta_sub]
  refine (S.mixed_delta Y (by positivity : 0 ≤ c*(2*r)) hp hi).trans ?_
  linarith only [mul_le_mul_of_nonneg_left h.mass (by positivity : 0 ≤ c*(2*r))]

/-- Weighted total-variation estimate, stated against bounded exponential tests. -/
theorem omega_bound {f g : ℝ → ℝ} (hf : Functional P F) {c : ℝ} (hc : 0 ≤ c)
    (ht : Test P (spectralGap Y D f)) (hu : Test P (spectralGap Y D g))
    (hb : ∀ z, |f z - g z| ≤ c * SVDBasis.halfWeight z) :
    |integralOmega F Y D f - integralOmega F Y D g| ≤
      c * (2*(Fintype.card I : ℝ)+28*r) * IntegralProbe.mass F := by
  rw [integralOmega,integralOmega,neg_sub_neg,abs_sub_comm]
  exact hf.compare ht hu (fun _ hs => h.half_exponential hc _ _ hb hs)

end Directions

end StrongAdditivity.IntegralProbe
