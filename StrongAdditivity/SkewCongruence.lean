import StrongAdditivity.CommonFactor

/-! # Congruence preserves the full space of alternating matrices -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {A : Type} [Fintype A] [DecidableEq A]

omit [DecidableEq A] in
theorem skew_congruent {H : CMatrix A} (h : Hᵀ = -H) (R : CMatrix A) :
    (R * H * Rᵀ)ᵀ = -(R * H * Rᵀ) := by
  simp only [Matrix.transpose_mul,Matrix.transpose_transpose,h,Matrix.neg_mul,
    Matrix.mul_neg,Matrix.mul_assoc]

/-- Both inclusions in the identity R A Rᵀ = A. -/
theorem skew_congruence {R : CMatrix A} (hr : IsUnit R) (X : CMatrix A) :
    Xᵀ = -X ↔ ∃ H : CMatrix A, Hᵀ = -H ∧ X = R * H * Rᵀ := by
  constructor
  · intro hx
    refine ⟨R⁻¹ * X * R⁻¹ᵀ,skew_congruent hx _,?_⟩
    have he := Matrix.mul_nonsing_inv R ((Matrix.isUnit_iff_isUnit_det _).mp hr)
    rw [← Matrix.mul_assoc R,← Matrix.mul_assoc R,he,Matrix.one_mul,Matrix.mul_assoc,
      ← Matrix.transpose_mul,he,Matrix.transpose_one,Matrix.mul_one]
  · rintro ⟨H,hh,rfl⟩
    exact skew_congruent hh R

theorem square_factor_unit {E : Type} (V : Matrix E A ℂ) (R : CMatrix A)
    (h : (V * R).rank = Fintype.card A) : IsUnit R := by
  have ht : R.mulVecLin.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_pi]
    exact R.rank_le_card_width.antisymm (h.symm.trans_le (Matrix.rank_mul_le_right _ _))
  exact Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp ht)

end StrongAdditivity
