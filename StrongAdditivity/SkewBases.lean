import StrongAdditivity.EquivalentAlternating
import StrongAdditivity.SkewCongruence

/-! # From arbitrary equivalence to unitary coordinates in Lemma S2 -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

open RankSpace

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

theorem onto_three (U : ReferenceIsometry Tri B) (hb : Fintype.card B = 3) :
    U.matrix * U.matrixᴴ = 1 := by
  have ht : U.matrix.mulVecLin.range = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [iso_range_dim,Module.finrank_pi,Fintype.card_fin,hb]
  apply Matrix.mulVec_injective
  funext y
  obtain ⟨v,rfl⟩ := LinearMap.range_eq_top.mp ht y
  rw [Matrix.one_mulVec,Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,Matrix.mul_assoc,
    U.isometry,Matrix.mul_one]

/-- A common change of coordinates carries the alternating factor onto itself.
The remaining maps are isometries, with the positive diagonal on the left. -/
theorem alternating_bases (P : Matrix B Tri ℂ) (Q : Matrix E Tri ℂ)
    (hp : P.rank = Fintype.card Tri) (hq : Q.rank = Fintype.card Tri) :
    ∃ (L : ReferenceIsometry Tri B) (R : ReferenceIsometry Tri E) (d : Tri → ℝ),
      (∀ i, 0 < d i) ∧ ∀ M : Matrix B E ℂ,
        (∃ H : CMatrix Tri, Hᵀ = -H ∧ M = P * H * Qᵀ) ↔
        ∃ H : CMatrix Tri, Hᵀ = -H ∧ M = L.matrix * (realDiag d * H) * R.matrixᵀ := by
  obtain ⟨L,R,d,T,hd,hL,hR⟩ := common_factor P Q hp hq
  have ht : IsUnit T := square_factor_unit R.matrix T (by rwa [← hR])
  have he (H : CMatrix Tri) :
      P * H * Qᵀ = L.matrix * (realDiag d * (T * H * Tᵀ)) * R.matrixᵀ := by
    rw [hL,hR,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  refine ⟨L,R,d,hd,fun M => ?_⟩
  constructor
  · rintro ⟨H,hh,rfl⟩
    exact ⟨_,skew_congruent hh T,he H⟩
  · rintro ⟨X,hx,rfl⟩
    obtain ⟨H,hh,rfl⟩ := (skew_congruence ht X).mp hx
    exact ⟨H,hh,(he H).symm⟩

end StrongAdditivity
