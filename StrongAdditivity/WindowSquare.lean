import StrongAdditivity.ProbeRectangle
import StrongAdditivity.WindowCS

/-! # Averaging the squared derivative estimate over the mixing interval -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {D δ C P : ℝ} {f : ℝ → ℝ} {q : Parameter → ℝ}

def densitySquare (q : Parameter → ℝ) (p : ℝ × ℝ) :=
  probeDensity p * q (coordinates p)

theorem rect_energy (hδ : 0 < δ) (hδ' : 2*δ ≤ 1/2)
    (hq : FiniteIntegral q) (hn : ∀ z, 0 ≤ q z) (D : ℝ) :
    (∫ p, densitySquare q p ∂rectangle D δ) ≤ iterated q := by
  rw [← product_integral hq]
  apply integral_mono_measure (rect_le hδ.le hδ') _ hq
  exact Eventually.of_forall fun p => mul_nonneg (Real.exp_pos _).le (hn _)

theorem rect_square (hd : 0 < D) (hδ : 0 < δ) (hδ' : 2*δ ≤ 1/2)
    (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hq : FiniteIntegral q) (hp : ∀ z, 0 ≤ q z)
    (h : ∀ c, |c| ≤ D → ∀ r ∈ Ioc δ (2*δ),
      δ * f c ≤ C*δ^2 + P * √(densitySquare q (c,r))) :
    δ^3 * windowInt D (fun t => f t ^ 2) ≤
      δ*(2*D)*(2*C^2*δ^4) + (2*P^2) * iterated q := by
  have hi : Integrable (densitySquare q) (rectangle D δ) :=
    Integrable.mono_measure hq (rect_le hδ.le hδ')
  have hm : (∫ p, δ^2 * f p.1 ^ 2 ∂rectangle D δ) ≤
      ∫ p, 2*C^2*δ^4 + (2*P^2) * densitySquare q p ∂rectangle D δ := by
    apply integral_mono_ae ((rect_integrable (show Continuous (fun t => f t ^ 2) by fun_prop) D δ).const_mul _)
      ((integrable_const _).add (hi.const_mul _))
    filter_upwards [rect_ae D δ] with ⟨c,r⟩ hr
    have he : 0 ≤ densitySquare q (c,r) := mul_nonneg (Real.exp_pos _).le (hp _)
    have hs := pow_le_pow_left₀ (mul_nonneg hδ.le (hn c)) (h c hr.1 r hr.2) 2
    have hb := sq_nonneg (C*δ^2 - P * √(densitySquare q (c,r)))
    simp only [Pi.add_apply]
    nlinarith only [hs,hb,congrArg (fun z => P^2*z) (Real.sq_sqrt he)]
  rw [integral_const_mul,rect_integral (show Continuous (fun t => f t ^ 2) by fun_prop) D hδ.le,
    integral_add (integrable_const _) (hi.const_mul _),rect_constant hd.le hδ.le,
    integral_const_mul] at hm
  rw [show δ^3 = δ^2*δ by ring,mul_assoc,windowInt]
  exact hm.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (rect_energy hδ hδ' hq hp D) (by positivity)))

end StrongAdditivity.IntegralProbe
