import StrongAdditivity.SpectralDirections
import StrongAdditivity.BorelPairings

/-! # The signed spectral difference, its mass and its first two moments -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {f g : GainMap I → ℝ} {F H : Average I}
variable {Y D T : I → CMatrix A} {p r l b : ℝ} {S : GainMap I}

/-- The positive atomic spectral measure evaluated by its finite sum. -/
def spectral {X L : Type} [Fintype X] [DecidableEq X] [Fintype L] [DecidableEq L]
    (V Z : Matrix X L ℂ) (f : ℝ → ℝ) :=
  (Classical.choice (svd_exists V)).moment Z f

def spectralGap (Y D : I → CMatrix A) (f : ℝ → ℝ) (S : GainMap I) :=
  S.delta (spectral (combine S.K Y) (combine S.K D) f) (fun i => spectral (Y i) (D i) f)

/-- Integral against the signed spectral difference, with the single blocks first. -/
def integralOmega (F : Average I) (Y D : I → CMatrix A) (f : ℝ → ℝ) :=
  -F (spectralGap Y D f)

namespace Directions
variable (h : Directions P Y D T r p)
include h

theorem total_zero (hs : P S) : spectralGap Y D (fun _ => 1) S = 0 := by
  obtain ⟨_,hz⟩ := h.fit S hs
  unfold spectralGap spectral
  simp only [SVDBasis.moment_const _ (h.weak S hs),SVDBasis.moment_const _ (hz.d _),one_mul]
  exact S.delta_mass _

theorem linear_spectral (hs : P S) :
    spectralGap Y D id S = ip (combine S.K D) (S.residual Y D) := by
  obtain ⟨_,hz⟩ := h.fit S hs
  unfold spectralGap spectral
  simp only [SVDBasis.moment_first _ (h.weak S hs),SVDBasis.moment_first _ (hz.d _)]
  exact S.linear_pair _ _

theorem quadratic_spectral (hs : P S) :
    spectralGap Y D (fun z => z^2) S = hsSq (S.residual Y D) +
      2 * ip (combine S.K (omegaBlocks Y D)) (S.residual Y D) := by
  obtain ⟨_,hz⟩ := h.fit S hs
  unfold spectralGap spectral
  simp only [SVDBasis.moment_second _ (h.weak S hs),SVDBasis.moment_second _ (hz.d _)]
  exact S.quadratic_pair _ _

variable (hf : Functional P F)
include hf

theorem omega_zero : integralOmega F Y D (fun _ => 1) = 0 := by
  have ht := Test.const P 0
  have he : F (spectralGap Y D (fun _ => 1)) = F (fun _ => 0) :=
    hf.congr (ht.congr fun S hs => (h.total_zero hs).symm) ht fun _ hs => h.total_zero hs
  rw [integralOmega,he,hf.const,zero_mul,neg_zero]

variable (hl : LogBounds P Y l b)
include hl

theorem omega_first : integralOmega F Y D id =
    -F (fun S => ip (combine S.K D) (S.residual Y D)) := by
  have ht := hl.residual_test D D
  exact congrArg Neg.neg (hf.congr (ht.congr fun S hs => (h.linear_spectral hs).symm)
    ht fun _ hs => h.linear_spectral hs)

theorem omega_second : integralOmega F Y D (fun z => z^2) =
    -(F (fun S => hsSq (S.residual Y D)) +
      2 * F (fun S => ip (combine S.K (omegaBlocks Y D)) (S.residual Y D))) := by
  have hu := hl.square_test D
  have hv := (hl.residual_test D (omegaBlocks Y D)).scale 2
  rw [← hf.scale,← hf.add hu hv]
  exact congrArg Neg.neg (hf.congr ((hu.add hv).congr fun S hs => (h.quadratic_spectral hs).symm)
    (hu.add hv) fun _ hs => h.quadratic_spectral hs)

end Directions

end StrongAdditivity.IntegralProbe
