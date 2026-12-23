import StrongAdditivity.SecondCoefficient
import StrongAdditivity.SpectralDifference

/-! # Isolating the signed kernel in the second variation and integrating its bound -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {f g : GainMap I → ℝ} {F H : Average I}
variable {Y D T : I → CMatrix A} {C : CMatrix I} {p r b l m t : ℝ}

def omegaKernel (F : Average I) (Y D : I → CMatrix A) (t : ℝ) :=
  integralOmega F Y D (fun z => shiftKernel (z-t))

def rightPair (F : Average I) (Y D : I → CMatrix A) :=
  F (fun S => ip (combine S.K D) (S.rightLog Y D))

def pairingError (F : Average I) (C : CMatrix I) (Y D : I → CMatrix A) :=
  (blockCost C D).re - rightPair F Y D

namespace Directions
variable (h : Directions P Y D T r p) (hf : Functional P F) (hl : LogBounds P Y l m)
include h hf hl

theorem kernel_separation (ht : |t| ≤ fullWindow p) :
    omegaKernel F Y D t =
      rightPair F Y D - F (fun S => S.profile Y D t) := by
  have hg : Test P (fun S => S.kernelGap Y D t) := by
    exact ((h.expansion.profile_test ht).sub (hl.right_test D D)).congr
      (fun S _ => by rw [GainMap.profile,add_sub_cancel_left])
  change -F (fun S => S.kernelGap Y D t) = _
  unfold GainMap.profile rightPair
  rw [hf.add (hl.right_test D D) hg]
  ring

theorem kernel_lower (hd : Dominated F C) (hb : 0 ≤ b)
    (hg : (blockCost C Y).re - value F Y ≤ b*p^112)
    (ht : |t| ≤ fullWindow p) :
    -secondError p r b (IntegralProbe.mass F) - pairingError F C Y D ≤ omegaKernel F Y D t := by
  rw [h.kernel_separation hf hl ht,pairingError]
  have hh := h.coefficient_bound hf hd hb hg ht
  unfold secondForm at hh
  linarith only [hh]

theorem integrate_lower (he : Exact F) (hd : Dominated F C) (hb : 0 ≤ b)
    (hg : (blockCost C Y).re - value F Y ≤ b*p^112) :
    2 * fullWindow p * (-secondError p r b (IntegralProbe.mass F) - pairingError F C Y D) ≤
      2 * fullWindow p * rightPair F Y D -
        F (fun S => ∫ t in (-fullWindow p)..fullWindow p, S.profile Y D t) := by
  let R := fullWindow p
  let e := -secondError p r b (IntegralProbe.mass F) - pairingError F C Y D
  have hr : 0 ≤ R := fullWindow_nonneg h.pos h.small
  obtain ⟨hi,hu⟩ := h.expansion.integrate_profile hf he hr
  have hh : (∫ _ : ℝ in (-R)..R, e) ≤
      ∫ t in (-R)..R, rightPair F Y D - F (fun S => S.profile Y D t) := by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
      (intervalIntegrable_const.sub hi)
    intro t ht
    have ht' : |t| ≤ fullWindow p := abs_le.mpr ht
    exact (h.kernel_lower hf hl hd hb hg ht').trans_eq (h.kernel_separation hf hl ht')
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const,intervalIntegral.integral_const,smul_eq_mul,smul_eq_mul,
    sub_neg_eq_add,← two_mul,← hu] at hh
  exact hh

end Directions

end StrongAdditivity.IntegralProbe
