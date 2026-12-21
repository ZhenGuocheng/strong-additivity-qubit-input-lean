import StrongAdditivity.Rectangular
import StrongAdditivity.Conditionals

/-! # Local changes of coordinates and reduction to square block sizes -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

variable {I B E A C D F : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype A] [DecidableEq A] [Fintype C] [DecidableEq C]
  [Fintype D] [DecidableEq D] [Fintype F] [DecidableEq F]

omit [DecidableEq I] in
theorem combine_transport (K : I → Matrix B E ℂ) (Y : I → Matrix D F ℂ)
    (L : ReferenceIsometry D A) (R : ReferenceIsometry F C) :
    combine K (transportBlocks Y L R) = ((reflIso B).prod L).matrix *
      combine K Y * ((reflIso E).prod R).matrixᴴ := by
  rw [combine, combine, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (K i).kronecker (L.matrix * Y i * R.matrixᴴ) =
    (1 : CMatrix B).kronecker L.matrix * (K i).kronecker (Y i) *
    ((1 : CMatrix E).kronecker R.matrix)ᴴ
  rw [show ((1 : CMatrix E).kronecker R.matrix)ᴴ =
        (1 : CMatrix E)ᴴ.kronecker R.matrixᴴ from Matrix.conjTranspose_kronecker _ _,
      Matrix.conjTranspose_one,
      show (1 : CMatrix B).kronecker L.matrix * (K i).kronecker (Y i) =
        ((1 : CMatrix B) * K i).kronecker (L.matrix * Y i) from
        (Matrix.mul_kronecker_mul _ _ _ _).symm,
      Matrix.one_mul]
  have he := Matrix.mul_kronecker_mul (K i) (1 : CMatrix E) (L.matrix * Y i) R.matrixᴴ
  rw [Matrix.mul_one] at he
  exact he

omit [DecidableEq I] in
theorem J₀_transport (K : I → Matrix B E ℂ) (M : CMatrix I) (Y : I → Matrix D F ℂ)
    (L : ReferenceIsometry D A) (R : ReferenceIsometry F C) :
    J₀ K M (transportBlocks Y L R) = J₀ K M Y := by
  rw [J₀, combine_transport, G_isometries, blockCost_transport]
  simp only [transportBlocks, G_isometries, J₀]

/-- Pad to a common square space. The two embeddings need not have the same
image. Entropy and all matrix entries of the Gram cost are preserved. -/
theorem pad_square (V : ReferenceIsometry I (B × E)) (y : PureVector (I × (D × F))) :
    ∃ w : PureVector (I × ((D ⊕ F) × (D ⊕ F))), ∀ M : CMatrix I,
      blockObjective V M w = blockObjective V M y := by
  let L := selectColumns (1 : Matrix.unitaryGroup (D ⊕ F) ℂ)
    (⟨Sum.inl, Sum.inl_injective⟩ : D ↪ D ⊕ F)
  let R := selectColumns (1 : Matrix.unitaryGroup (D ⊕ F) ℂ)
    (⟨Sum.inr, Sum.inr_injective⟩ : F ↪ D ⊕ F)
  let Y := transportBlocks (blocks y) L R
  have hy : tupleMass Y = 1 := (tupleMass_transport _ L R).trans (blocks_unit y)
  refine ⟨pack Y hy, fun M => ?_⟩
  rw [← J₀_eq, ← J₀_eq, blocks_pack]
  exact J₀_transport _ _ _ L R

theorem dominance_of_square (V : ReferenceIsometry I (B × E))
    (h : ∀ {J : Type} [Fintype J] [DecidableEq J] (z : PureVector (I × (J × J))),
      ScalarDominance V z) (y : PureVector (I × (D × F))) : ScalarDominance V y := by
  obtain ⟨w, hw⟩ := pad_square V y
  intro M hm
  rw [← hw]
  exact h w M hm

end StrongAdditivity
