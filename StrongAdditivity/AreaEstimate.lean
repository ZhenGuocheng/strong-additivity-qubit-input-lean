import StrongAdditivity.DisplacementBudget

/-! # Comparing the integrated trial with the spectral quadratic form -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped MatrixOrder ComplexOrder

variable {I D F : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype F] [DecidableEq F]

namespace GainMap
variable {S : GainMap I} {Y D' Z : I → Matrix D F ℂ} {r c : ℝ}

theorem area_estimate [Nonempty I] [Nonempty D] (hr : 0 < r) (hr' : r ≤ 1)
    (hη : r^20 ≤ 1/6) (hg : S.Relative Y Z c) (hc : 0 < c) (hc' : c ≤ (r^2)⁻¹)
    (hy : tupleMass Y ≤ 2) (hz : tupleMass Z ≤ (r^2)⁻¹)
    (he : √(tupleMass (D' - Z)) ≤ r^128) :
    |S.area Y D' (r^24) (window r) - S.integratedTerm Y Z (window r)| ≤
      ((12*S.factor + 112*tupleMass Y)*r^6) * (2*window r) +
        48 * r^3 * c * tupleMass Y := by
  have hw := window_nonneg hr hr'
  have h₁ := S.profile_integral hg hc hw
  rw [window_tail hr] at h₁
  apply (abs_sub_le _ _ _).trans
  refine add_le_add (area_comparison hw ?_) h₁
  intro t ht
  rw [add_mul]
  apply (abs_sub_le _ _ _).trans
  have h₂ := S.flux_change Y D' Z t (pow_pos hr 24)
  exact add_le_add
    (h₂.trans (displacement_budget hr hr' ht (tupleMass_nonneg Y) hy (tupleMass_nonneg Z) hz
      (tupleMass_nonneg _) he S.factor_nonneg))
    ((flux_profile hg (pow_pos hr 24) (pow_pos hr 20) hη (shear_size hr ht hc')).trans
      (shear_budget hr hr' ht (tupleMass_nonneg _)))

end GainMap
end StrongAdditivity
