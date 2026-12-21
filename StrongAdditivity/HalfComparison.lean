import StrongAdditivity.HalfPower

/-! # Comparing fractional weights by operator monotonicity -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix Set
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

variable {A : Type} [Fintype A] [DecidableEq A] {X Y : CMatrix A} {r t : ℝ}

theorem halfPower_compare (hx : X.PosDef) (hy : Y.PosDef) (hr : 0 < r)
    (hr' : r ≤ 1) (h : r • X ≤ Y) (ht : t ∈ Icc (0:ℝ) 1) (M : CMatrix A) :
    HS (M * halfPower X t) ≤ √(r⁻¹) * HS (M * halfPower Y t) := by
  apply gram_transfer hr
  rw [halfPower_gram hx,halfPower_gram hy]
  have he := CFC.rpow_le_rpow ht h
  rw [matrix_smul_rpow hx hr] at he
  have hp : r ≤ r^t := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hr hr' ht.2
  exact (smul_le_smul_of_nonneg_right hp CFC.rpow_nonneg).trans he

end StrongAdditivity
