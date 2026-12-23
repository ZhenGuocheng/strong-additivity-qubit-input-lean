import StrongAdditivity.SpectralSides

/-! # Positive linear functionals of the two spectral measures -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {F : Average I}
variable {Y D T : I → CMatrix A} {p r : ℝ} {S : GainMap I} {f g : ℝ → ℝ}

def blockRule (F : Average I) (Y D : I → CMatrix A) (f : ℝ → ℝ) :=
  F (blockSpectrum Y D f)

def jointRule (F : Average I) (Y D : I → CMatrix A) (f : ℝ → ℝ) :=
  F (jointSpectrum Y D f)

namespace Directions
variable (h : Directions P Y D T r p) (hf : Functional P F)

include hf in
theorem blocks (Y D : I → CMatrix A) : MomentRule (blockRule F Y D) := by
  constructor
  · intro f g _ _
    have he : blockSpectrum Y D (fun z => f z + g z) =
        fun S => blockSpectrum Y D f S + blockSpectrum Y D g S := by
      funext S
      simp only [blockSpectrum,spectral,SVDBasis.moment_add,mul_add,Finset.sum_add_distrib]
    rw [blockRule,he]
    exact hf.add (block_test _ _ _ _) (block_test _ _ _ _)
  · intro f _ a
    have he : blockSpectrum Y D (fun z => a*f z) = fun S => a * blockSpectrum Y D f S := by
      funext S
      simp only [blockSpectrum,spectral,SVDBasis.moment_scale,Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    rw [blockRule,he,hf.scale]
    rfl
  · intro f g _ _ hfg
    apply hf.mono (block_test _ _ _ _) (block_test _ _ _ _)
    intro S _
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (SVDBasis.moment_mono _ _ hfg) (S.weight_nonneg i)

include h hf

theorem joint : MomentRule (jointRule F Y D) := by
  constructor
  · intro f g hu hv
    have he : jointSpectrum Y D (fun z => f z + g z) =
        fun S => jointSpectrum Y D f S + jointSpectrum Y D g S := by
      funext S
      exact SVDBasis.moment_add _ _ _ _
    rw [jointRule,he]
    exact hf.add (h.joint_test hu) (h.joint_test hv)
  · intro f _ a
    have he : jointSpectrum Y D (fun z => a*f z) = fun S => a * jointSpectrum Y D f S := by
      funext S
      exact SVDBasis.moment_scale _ _ _ _
    rw [jointRule,he,hf.scale]
    rfl
  · intro f g hu hv hfg
    exact hf.mono (h.joint_test hu) (h.joint_test hv) fun _ _ => SVDBasis.moment_mono _ _ hfg

theorem split_omega (ht : ExpTest f) :
    integralOmega F Y D f = blockRule F Y D f - jointRule F Y D f := by
  change -F (fun S => jointSpectrum Y D f S - blockSpectrum Y D f S) = _
  rw [hf.sub (h.joint_test ht) (block_test _ _ _ _),neg_sub]
  rfl

theorem half_sum :
    blockRule F Y D SVDBasis.halfWeight + jointRule F Y D SVDBasis.halfWeight ≤
      (2*(Fintype.card I : ℝ) + 28*r) * IntegralProbe.mass F := by
  have h₁ := hf.mono (block_test P Y D SVDBasis.halfWeight) (.const _ (4*r))
    fun _ hs => h.block_half hs
  have h₂ := hf.mono (h.joint_test .half) (.const _ (2*(Fintype.card I : ℝ) + 24*r))
    fun _ hs => h.joint_half hs
  rw [hf.const] at h₁ h₂
  unfold blockRule jointRule
  linarith only [h₁,h₂]

end Directions

end StrongAdditivity.IntegralProbe
