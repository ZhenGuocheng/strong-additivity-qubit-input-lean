import StrongAdditivity.Classification

/-! # Support on a subspace of dimension at most two on one side -/

noncomputable section
namespace StrongAdditivity.RankSpace
open Matrix

variable {T I J : Type} [Fintype J]

def SmallRange (M : T → Matrix I J ℂ) :=
  ∃ S : Submodule ℂ (I → ℂ), Module.finrank ℂ S ≤ 2 ∧
    ∀ z, (M z).mulVecLin.range ≤ S

theorem small_of_factor {N : Type} [Fintype N] {M : T → Matrix I J ℂ}
    (A : Matrix I N ℂ) (hA : A.rank ≤ 2) (he : ∀ z, ∃ Y, M z = A * Y) :
    SmallRange M := by
  refine ⟨A.mulVecLin.range, hA, fun z => ?_⟩
  obtain ⟨Y,hY⟩ := he z
  rw [hY, Matrix.mulVecLin_mul]
  exact LinearMap.range_comp_le_range _ _

theorem LeftTwo.small {M : T → Matrix I J ℂ} (h : LeftTwo M) : SmallRange M := by
  obtain ⟨l,m,hh⟩ := h
  let A : Matrix I (Fin 2) ℂ := Matrix.of fun i => ![l i,m i]
  apply small_of_factor A (by simpa using Matrix.rank_le_card_width A)
  intro z
  obtain ⟨r,s,he⟩ := hh z
  refine ⟨Matrix.of ![r,s], ?_⟩
  ext i j
  simpa [A, Matrix.mul_apply, Fin.sum_univ_succ] using he i j

omit [Fintype J] in
theorem RightTwo.small [Fintype I] {M : T → Matrix I J ℂ} (h : RightTwo M) :
    SmallRange (fun z => (M z)ᵀ) := by
  apply LeftTwo.small
  obtain ⟨p,q,hh⟩ := h
  refine ⟨p,q,fun z => ?_⟩
  obtain ⟨l,m,he⟩ := hh z
  exact ⟨l,m,fun i j => by simp only [transpose_apply, he, mul_comm]⟩

end StrongAdditivity.RankSpace
