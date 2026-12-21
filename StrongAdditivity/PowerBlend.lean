import StrongAdditivity.ScaledExp

/-! # A scalar contraction for a power commutator with a complementary weight -/

noncomputable section
namespace StrongAdditivity
open Real Set

theorem power_blend {x y t : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : t ∈ Icc (0:ℝ) 1) :
    ((x^t-y^t) * y^(1-t))^2 ≤ (x-y)^2 := by
  have he (z : ℝ) (hz : 0 < z) : z^t * z^(1-t) = z := by
    rw [← Real.rpow_add hz,add_sub_cancel,Real.rpow_one]
  rw [sub_mul,he y hy,← sq_abs,← sq_abs (x-y)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have h₁ := sub_nonneg.mpr ht.2
  rcases le_total y x with h|h
  · have hl : y ≤ x^t * y^(1-t) := (he y hy).symm.trans_le
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hy.le h ht.1) (by positivity))
    have hu : x^t * y^(1-t) ≤ x :=
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy.le h h₁)
        (by positivity : 0 ≤ x^t)).trans_eq (he x hx)
    rw [abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg (sub_nonneg.mpr h)]
    exact sub_le_sub hu le_rfl
  · have hu : x^t * y^(1-t) ≤ y :=
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le h ht.1)
        (by positivity : 0 ≤ y^(1-t))).trans_eq (he y hy)
    have hl : x ≤ x^t * y^(1-t) := (he x hx).symm.trans_le
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.le h h₁) (by positivity))
    rw [abs_of_nonpos (sub_nonpos.mpr hu),abs_of_nonpos (sub_nonpos.mpr h)]
    exact neg_le_neg (sub_le_sub hl le_rfl)

end StrongAdditivity
