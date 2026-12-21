import StrongAdditivity.RankChart
import StrongAdditivity.RankLine
import StrongAdditivity.RankAlternating

/-! # Algebraic classification for maximum rank two

The proof starts from three by three minors. It also covers spaces
with nontrivial common kernels or ranges in proper subspaces.
-/

noncomputable section
namespace StrongAdditivity
open Matrix

namespace RankSpace

variable {I J T : Type} [AddCommGroup T] [Module ℂ T]

theorem Chart.classify (R : Chart T I J) (l m : I → ℂ) (p q : J → ℂ) :
    Classified (R.array l m p q) := by
  by_cases h : R.Separated
  · by_cases hx : ∃ i z, R.x i z ≠ 0 ∨ R.y i z ≠ 0
    · obtain ⟨i,z,hxz⟩ := hx
      by_cases hu : ∃ j w, R.u j w ≠ 0 ∨ R.v j w ≠ 0
      · obtain ⟨j,w,huw⟩ := hu
        exact Or.inr (Or.inr (Or.inl (R.separated_cross h l m p q hxz huw)))
      · push Not at hu
        refine Or.inr (Or.inl ⟨p,q,fun z => ⟨
          fun i => l i * R.a z + m i * R.c z + R.x i z,
          fun i => l i * R.b z + m i * R.d z + R.y i z, fun i j => ?_⟩⟩)
        rw [Chart.array, Matrix.of_apply, (hu j z).1, (hu j z).2]
        ring
    · push Not at hx
      refine Or.inl ⟨l,m,fun z => ⟨
        fun j => R.a z * p j + R.b z * q j + R.u j z,
        fun j => R.c z * p j + R.d z * q j + R.v j z, fun i j => ?_⟩⟩
      rw [Chart.array, Matrix.of_apply, (hx i z).1, (hx i z).2, zero_mul, zero_mul,
        add_zero, add_zero]
  · unfold Chart.Separated at h
    push Not at h
    obtain ⟨i,j,s,t,hst⟩ := h
    exact Or.inr (Or.inr (Or.inr (R.alternating_of_mixed l m p q hst)))

theorem classify [Fintype I] [Fintype J] (M : T →ₗ[ℂ] Matrix I J ℂ)
    (hM : ∀ z, (M z).rank ≤ 2) (hw : ∃ w, 1 < (M w).rank) : Classified M := by
  obtain ⟨w,hw⟩ := hw
  obtain ⟨P⟩ := has_pivot M hw
  obtain ⟨R,l,m,p,q,he⟩ := P.has_chart hM
  rw [he]
  exact R.classify l m p q

end RankSpace

def supportMatrix {I J : Type} (K : Submodule ℂ (I × J → ℂ)) : K →ₗ[ℂ] Matrix I J ℂ where
  toFun v := coeff v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem classify_support {I J : Type} [Fintype I] [Fintype J] (K : Submodule ℂ (I × J → ℂ))
    (hK : UpperRankLE K 2) : UpperRankLE K 1 ∨ RankSpace.Classified (supportMatrix K) := by
  by_cases h : UpperRankLE K 1
  · exact Or.inl h
  unfold UpperRankLE at h
  push Not at h
  obtain ⟨v,hv,hr⟩ := h
  exact Or.inr (RankSpace.classify (supportMatrix K) (fun z => hK z z.property)
    ⟨⟨v,hv⟩,hr⟩)

end StrongAdditivity
