import StrongAdditivity.OmegaMeasure
import StrongAdditivity.MomentTests

/-! # Mass, moments and shifted kernel inequalities for the signed measure -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {F : Average I}
variable {Y D T : I → CMatrix A} {p r : ℝ} {S : GainMap I} {f g : ℝ → ℝ}

variable {l m b t : ℝ} {C : CMatrix I}

theorem id_le_half (z : ℝ) : |z| ≤ 2 * SVDBasis.halfWeight z := by
  unfold SVDBasis.halfWeight
  linarith only [Real.add_one_le_exp (|z|/2)]

theorem shift_le_half (t z : ℝ) :
    |shiftKernel (z-t)| ≤ (4+|t|) * SVDBasis.halfWeight z := by
  rw [abs_of_pos (shiftKernel_pos _),shiftKernel_split]
  have hu := (kernelTail_le (z-t)).trans
    (mul_le_of_le_one_right (by norm_num : (0:ℝ) ≤ 2)
      (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (z-t)])))
  have hp := le_abs_self z
  have hq := neg_le_abs t
  have he := id_le_half z
  have h₁ := one_le_half z
  have h₂ := le_mul_of_one_le_right (abs_nonneg t) h₁
  rcases le_total (z-t) 0 with ht|ht
  · rw [max_eq_right ht]
    nlinarith only [hu,h₁,h₂,abs_nonneg t]
  · rw [max_eq_left ht]
    nlinarith only [hu,hp,hq,he,h₁,h₂]

theorem continuous_kernelIntegral (R : ℝ) : Continuous (kernelIntegral R) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun z t => shiftKernel (z-t))
    (continuous_shiftKernel.comp (continuous_fst.sub continuous_snd)) (-R) R

theorem continuous_polynomial (R : ℝ) : Continuous (polynomial R) := by
  unfold polynomial
  fun_prop

namespace Directions
variable (h : Directions P Y D T r p) (hf : Functional P F) (hl : LogBounds P Y l m)

theorem mass_zero :
    (∫ᵛ _ : ℝ, (1:ℝ) ∂<•(h.omega hf)) = 0 := by
  rw [h.omega_integral hf continuous_const (c := 1) zero_le_one (by
    intro z; simpa using one_le_half z)]
  exact h.omega_zero hf

include hl

theorem first_integral :
    (∫ᵛ z, z ∂<•(h.omega hf)) =
      -F (fun S => ip (combine S.K D) (S.residual Y D)) := by
  rw [h.omega_integral hf (f := fun z => z) continuous_id (c := 2) (by norm_num) id_le_half]
  exact h.omega_first hf hl

theorem second_integral :
    (∫ᵛ z, z^2 ∂<•(h.omega hf)) =
    -(F (fun S => hsSq (S.residual Y D)) +
      2 * F (fun S => ip (combine S.K (omegaBlocks Y D)) (S.residual Y D))) := by
  rw [h.omega_integral hf (f := fun z => z^2) (continuous_id.pow 2) (c := 8) (by norm_num) (by
    intro z
    rw [abs_of_nonneg (sq_nonneg _)]
    exact sq_le_exp_half z)]
  exact h.omega_second hf hl

theorem shift_integral (hd : Dominated F C) (hb : 0 ≤ b)
    (hg : (blockCost C Y).re - value F Y ≤ b*p^112) (ht : |t| ≤ fullWindow p) :
    -secondError p r b (IntegralProbe.mass F) - pairingError F C Y D ≤
      ∫ᵛ z, shiftKernel (z-t) ∂<•(h.omega hf) := by
  have hu : Continuous fun z => shiftKernel (z-t) :=
    continuous_shiftKernel.comp (continuous_id.sub continuous_const)
  rw [h.omega_integral hf hu (c := 4+|t|) (by positivity) (shift_le_half t)]
  exact h.kernel_lower hf hl hd hb hg ht

end Directions

end StrongAdditivity.IntegralProbe
