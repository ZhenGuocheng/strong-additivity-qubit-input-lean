import StrongAdditivity.FrameGram

/-! # The compact spaces have dimension equal to the sum of the coefficient ranks -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace CoefficientFrame
open scoped Kronecker MatrixOrder ComplexOrder

variable {I B E : Type} [Fintype B] [DecidableEq B] [Fintype E] [DecidableEq E]

theorem compact_dimension {K : Matrix B E ℂ} (s : SVDBasis K) :
    Fintype.card s.A = K.rank := by
  have h : s.L.matrixᴴ * K * s.R.matrix = realDiag s.d := by
    have w := congrArg (fun V => s.L.matrixᴴ * V * s.R.matrix) s.eqn
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,s.L.isometry,Matrix.one_mul,
      Matrix.mul_assoc (realDiag s.d),s.R.isometry,Matrix.mul_one] at w
    exact w
  have ht : realDiag (fun i => (s.d i)⁻¹) * (s.L.matrixᴴ * K * s.R.matrix) = 1 := by
    rw [h,realDiag_inv _ s.pos]
  refine le_antisymm ?_ ?_
  · calc
      Fintype.card s.A = Matrix.rank (1 : CMatrix s.A) := Matrix.rank_one.symm
      _ = _ := congrArg Matrix.rank ht.symm
      _ ≤ _ := Matrix.rank_mul_le_right _ _
      _ ≤ _ := Matrix.rank_mul_le_left _ _
      _ ≤ _ := Matrix.rank_mul_le_right _ _
  · have he := congrArg Matrix.rank s.eqn
    exact he.trans_le ((Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_mul_le_left _ _).trans s.L.matrix.rank_le_card_width))

variable [Fintype I] {K : I → Matrix B E ℂ}

theorem frame_dimension (s : ∀ i, SVDBasis (K i)) :
    Fintype.card (Σ i, (s i).A) = ∑ i, (K i).rank := by
  simp only [Fintype.card_sigma,compact_dimension]

theorem uniform_weights (s : ∀ i, SVDBasis (K i)) :
    ∃ b : ℝ, 0 < b ∧ ∀ i j, b ≤ (s i).d j ^ 2 := by
  classical
  let A := Σ i, (s i).A
  let f : A → ℝ := fun j => (s j.1).d j.2 ^ 2
  by_cases h : Nonempty A
  · obtain ⟨x,_,hx⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨f x,pow_pos ((s x.1).pos x.2) _,fun i j => hx ⟨i,j⟩ (Finset.mem_univ _)⟩
  · exact ⟨1,one_pos,fun i j => (h ⟨⟨i,j⟩⟩).elim⟩

end CoefficientFrame

end StrongAdditivity
