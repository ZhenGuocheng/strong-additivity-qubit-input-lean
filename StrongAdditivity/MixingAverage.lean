import StrongAdditivity.WindowSquare

/-! # The inverse three-halves power from averaging on the mixing interval -/

noncomputable section
namespace StrongAdditivity.IntegralProbe
open QIT Matrix
open MeasureTheory Filter Topology
open scoped ComplexOrder MatrixOrder

open Set
variable {D δ C P : ℝ} {f : ℝ → ℝ} {q : Parameter → ℝ}

theorem window_estimate (hd : 0 < D) (hδ : 0 < δ) (hδ' : 2*δ ≤ 1/2)
    (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hq : FiniteIntegral q) (hp : ∀ z, 0 ≤ q z)
    (h : ∀ c, |c| ≤ D → ∀ r ∈ Ioc δ (2*δ),
      δ * f c ≤ C*δ^2 + P * √(densitySquare q (c,r))) :
    windowInt D f ^ 2 ≤ 8*D^2*C^2*δ^2 + 4*D*P^2*(δ⁻¹)^3*iterated q := by
  have he := rect_square hd hδ hδ' hf hn hq hp h
  have hs := window_cs hd hf
  apply le_of_mul_le_mul_left _ (pow_pos hδ 3)
  calc
    _ ≤ (2*D) * (δ^3 * windowInt D (fun t => f t^2)) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_left he (show 0 ≤ 2*D by positivity)).trans
      apply le_of_eq
      field_simp
      ring

theorem window_average (hd : 0 < D) (hδ : 0 < δ) (hδ' : 2*δ ≤ 1/2)
    (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hq : FiniteIntegral q) (hp : ∀ z, 0 ≤ q z)
    (h : ∀ c, |c| ≤ D → ∀ r ∈ Ioc δ (2*δ),
      δ * f c ≤ C*δ^2 + P * √(densitySquare q (c,r))) :
    windowInt D f ≤ √(8*D^2*C^2)*δ + √(4*D*P^2)*√((δ⁻¹)^3)*√(iterated q) := by
  have he := window_estimate hd hδ hδ' hf hn hq hp h
  have hi : 0 ≤ iterated q := by
    rw [← product_integral hq,weighted]
    exact integral_nonneg fun z => mul_nonneg (Real.exp_pos _).le (hp _)
  apply le_of_sq_le_sq _ (by positivity)
  apply he.trans
  rw [add_sq,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0 ≤ 8*D^2*C^2),
    Real.sq_sqrt (by positivity : 0 ≤ 4*D*P^2), Real.sq_sqrt (by positivity : 0 ≤ (δ⁻¹)^3),
    Real.sq_sqrt hi]
  exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl

end StrongAdditivity.IntegralProbe
