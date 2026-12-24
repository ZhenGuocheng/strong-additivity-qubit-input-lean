import StrongAdditivity.SchmidtExpansion

/-! # The Schmidt length and the two spans of the active Schmidt vectors -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace SchmidtExpansion

variable {A C : Type} [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
    {z : PureVector (A × C)} (s : SchmidtExpansion z)

theorem factor :
    coeff z.amp = s.X.matrix * realDiag (fun i => Real.sqrt (s.p i)) * s.Y.matrixᵀ :=
  (expansion_iff ..).mp s.expand

theorem card : Fintype.card s.I = schmidtRank z.amp := by
  let b : SVDBasis (coeff z.amp) :=
    ⟨s.I,s.X,conjugate s.Y,fun i => Real.sqrt (s.p i),
      fun i => Real.sqrt_pos.mpr (s.pos i),by rw [conjugate_adjoint]; exact s.factor⟩
  exact CoefficientFrame.compact_dimension b

theorem left : supp z.state.marginalA = s.X.matrix.mulVecLin.range := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [coeff_range,s.factor,Matrix.mul_assoc,Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [iso_range_dim,s.card,← rank_eq_dim,rank_left]

theorem right : supp z.state.marginalB = s.Y.matrix.mulVecLin.range := by
  apply Submodule.eq_of_le_of_finrank_le
  · rw [coeff_range_right,s.factor,Matrix.transpose_mul,Matrix.transpose_transpose,
      Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  · rw [iso_range_dim,s.card,← rank_eq_dim,rank_right]

end SchmidtExpansion

end StrongAdditivity
