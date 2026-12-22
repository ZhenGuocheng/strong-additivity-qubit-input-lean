import StrongAdditivity.ProperAlternating
import StrongAdditivity.ReducedSpace
import StrongAdditivity.UnitaryCross
import StrongAdditivity.UpperOneCross

/-! # Exact classification for full local supports (Lemma S2) -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT RankSpace

variable {B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

/-- Both changes of coordinates are onto isometries. The equivalence
of membership asserts equality with the whole scaled alternating space. -/
def FullScaledSkew (K : Submodule ℂ (B × E → ℂ)) : Prop :=
  Fintype.card B = 3 ∧ Fintype.card E = 3 ∧
  ∃ (L : ReferenceIsometry Tri B) (R : ReferenceIsometry Tri E) (d : Tri → ℝ),
    L.matrix * L.matrixᴴ = 1 ∧ R.matrix * R.matrixᴴ = 1 ∧ (∀ i, 0 < d i) ∧
    ∀ M : Matrix B E ℂ, M ∈ (supportMatrix K).range ↔ ∃ H : CMatrix Tri,
      Hᵀ = -H ∧ M = L.matrix * (realDiag d * H) * R.matrixᵀ

theorem full_alternating (K : Submodule ℂ (B × E → ℂ)) (hr : Reduced K)
    (hs : ScaledSkew (supportMatrix K)) (hn : ¬ Cross (supportMatrix K)) :
    FullScaledSkew K := by
  obtain ⟨L,R,d,hd,he⟩ := hs
  obtain ⟨hb,hl⟩ := hr.1.dimension L (by
    intro x
    obtain ⟨H,_,hx⟩ := he x
    exact ⟨_,hx.trans (Matrix.mul_assoc ..)⟩)
  obtain ⟨he',hr'⟩ := hr.2.dimension R (by
    intro x
    obtain ⟨H,_,hx⟩ := he x
    rw [hx,Matrix.transpose_mul,Matrix.transpose_transpose]
    exact ⟨_,rfl⟩)
  let P := L.matrix * realDiag d
  have hP (z : Tri → ℂ) : alternatingImage P R.matrix z =
      L.matrix * (realDiag d * alternatingMap z) * R.matrixᵀ := by
    change L.matrix * realDiag d * alternatingMap z * R.matrixᵀ = _
    rw [Matrix.mul_assoc L.matrix]
  have him (x : K) : ∃ z, supportMatrix K x = alternatingImage P R.matrix z := by
    obtain ⟨H,hh,hx⟩ := he x
    obtain ⟨z,rfl⟩ := alternating_onto H hh
    exact ⟨z,hx.trans (hP z).symm⟩
  refine ⟨hb,he',L,R,d,hl,hr',hd,fun M => ?_⟩
  constructor
  · rintro ⟨x,rfl⟩
    exact he x
  · rintro ⟨H,hh,rfl⟩
    obtain ⟨z,rfl⟩ := alternating_onto H hh
    rw [← hP]
    by_contra hv
    exact hn (proper_image_cross K P R.matrix him hv)

/-- Lemma S2 in subspace form. -/
theorem reduced_classification (K : Submodule ℂ (B × E → ℂ))
    (hb : 3 ≤ Fintype.card B) (he : 3 ≤ Fintype.card E)
    (hr : Reduced K) (hu : UpperRankLE K 2) : UnitaryCross K ∨ FullScaledSkew K := by
  let : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  let : Nonempty E := Fintype.card_pos_iff.mp (by omega)
  by_cases hc : Cross (supportMatrix K)
  · exact Or.inl (unitary_cross K hc)
  right
  rcases local_classification K hu with h1|hl|hr'|h|hs
  · exact (hc (upper_one_cross K h1)).elim
  · exact (hr.1.not_small hb hl).elim
  · exact (hr.2.not_small he hr').elim
  · exact (hc h).elim
  · exact full_alternating K hr hs hc

/-- Lemma S2 for the actual support of a state with both local supports full. -/
theorem support_classification (ρ : State (B × E))
    (hb : 3 ≤ Fintype.card B) (he : 3 ≤ Fintype.card E)
    (hl : supp ρ.marginalA = ⊤) (hr : supp ρ.marginalB = ⊤) (hu : UpperRankLE (supp ρ) 2) :
    UnitaryCross (supp ρ) ∨ FullScaledSkew (supp ρ) :=
  reduced_classification _ hb he (reduced_of_full ρ hl hr) hu

end StrongAdditivity
