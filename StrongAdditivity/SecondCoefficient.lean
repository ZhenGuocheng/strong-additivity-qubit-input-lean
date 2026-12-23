import StrongAdditivity.UniformExpansion
import StrongAdditivity.SpectralDirections
import StrongAdditivity.FullUpper

/-! # The averaged second coefficient and its uniform lower bound -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {P : GainMap I → Prop} {f g : GainMap I → ℝ} {F H : Average I}
variable {Y D T : I → CMatrix A} {C : CMatrix I} {p r b : ℝ}

def secondForm (F : Average I) (C : CMatrix I) (Y D : I → CMatrix A) (t : ℝ) :=
  (blockCost C D).re - F (fun S => S.profile Y D t)

def secondError (p r b m : ℝ) := 2*b*p^32 + 2*r^2*p^48*m

namespace Directions
variable (h : Directions P Y D T r p)
include h

theorem expansion : UniformExpansion P Y D (fullWindow p) (2*r^2*(p^16)⁻¹) :=
  ⟨fun _ hk _ ht _ hs => h.coefficient_error hk ht hs⟩

theorem coefficient_bound (hf : Functional P F) (hd : Dominated F C)
    (hb : 0 ≤ b) (hg : (blockCost C Y).re - value F Y ≤ b*p^112)
    {t : ℝ} (ht : |t| ≤ fullWindow p) :
    -secondError p r b (IntegralProbe.mass F) ≤ secondForm F C Y D t := by
  have hp := h.pos
  have hu := h.expansion.averaged_error hf (pow_pos hp 32) ht
  rw [hf.flux,show (p^32)^2 * (2*r^2*(p^16)⁻¹) = 2*r^2*p^48 by field_simp] at hu
  have hx := hd (trialTuple Y D (copyScale t) (p^32))
  rw [cost_trial,copyScale_sq] at hx
  have ha := full_budget hp h.small ht hb hg
  have hc : (value F (trialTuple Y D (copyScale t) (p^32)) -
      (1+Real.exp t) * value F Y) / (p^32)^2 ≤ (blockCost C D).re + 2*b*p^32 := by
    rw [div_le_iff₀ (by positivity)] at ha ⊢
    linarith only [hx,ha]
  unfold secondForm secondError
  linarith only [hc,(abs_le.mp hu).1]

theorem coefficient_integrable (hf : Functional P F) (he : Exact F) (C : CMatrix I) :
    IntervalIntegrable (secondForm F C Y D) volume (-fullWindow p) (fullWindow p) :=
  intervalIntegrable_const.sub (h.expansion.integrate_profile hf he
    (fullWindow_nonneg h.pos h.small)).1

end Directions

end StrongAdditivity.IntegralProbe
