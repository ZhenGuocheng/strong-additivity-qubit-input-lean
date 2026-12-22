import StrongAdditivity.CommutatorTrace

/-! # Cauchy–Schwarz for the cost of a family of spectral cuts -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open Set
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A} {U : BasisU A}
    {d : A → ℝ} {t b : ℝ}
variable {δ x y : ℝ}

omit [DecidableEq A] in
theorem cut_cs (X : CMatrix A) (g : A → A → ℝ) :
    (∑ i, ∑ j, g i j * Complex.normSq (X i j)) ≤
      HS X * √(∑ i, ∑ j, (g i j)^2 * Complex.normSq (X i j)) := by
  have he := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (A × A))
    (fun p => ‖X p.1 p.2‖) (fun p => g p.1 p.2 * ‖X p.1 p.2‖)
  have hh (r s : ℝ) : r*(s*r) = s*r^2 := by ring
  simp only [Fintype.sum_prod_type,hh,mul_pow,← Complex.normSq_eq_norm_sq] at he
  rwa [HS_sqrt,hsSq_sum]

theorem capped_cut (hδ : 0 < δ) (hd : δ ≤ 1) (x : ℝ) :
    min 1 (δ⁻¹*|x|) ≤ δ⁻¹ * min 1 |x| := by
  rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr hδ.le),mul_one]
  exact min_le_min ((one_le_inv₀ hδ).mpr hd) le_rfl

theorem capped_sq (x : ℝ) : (min 1 |x|)^2 = min 1 (x^2) := by
  rcases le_total 1 |x| with h|h
  · have he := pow_le_pow_left₀ zero_le_one h 2
    rw [one_pow,sq_abs] at he
    rw [min_eq_left h,one_pow,min_eq_left he]
  · have he := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [one_pow,sq_abs] at he
    rw [min_eq_right h,sq_abs,min_eq_right he]

end StrongAdditivity
