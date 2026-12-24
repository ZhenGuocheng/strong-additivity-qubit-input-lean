import StrongAdditivity.SchmidtFrames

/-! # Transport of the positive Schmidt expansion through both dilations -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix

namespace SchmidtExpansion

variable {A B C D I : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
    {z : PureVector (A × C)}

/-- Applying both isometries preserves the probabilities and maps the two families. -/
def lift (s : SchmidtExpansion z) (V : ReferenceIsometry A B) (W : ReferenceIsometry C D) :
    SchmidtExpansion (liftKet (V.prod W) z) where
  I := s.I
  X := V.comp s.X
  Y := W.comp s.Y
  p := s.p
  pos := s.pos
  expand := by
    apply (expansion_iff ..).mpr
    change coeff ((V.prod W).matrix *ᵥ z.amp) =
      V.matrix * s.X.matrix * _ * (W.matrix * s.Y.matrix)ᵀ
    rw [coeff_local,s.factor,Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]

theorem range_comp (V : ReferenceIsometry A B) (X : ReferenceIsometry I A) :
    (V.comp X).matrix.mulVecLin.range = imageSpace V X.matrix.mulVecLin.range := by
  change (V.matrix * X.matrix).mulVecLin.range = _
  rw [Matrix.mulVecLin_mul,LinearMap.range_comp]
  rfl

theorem images (s : SchmidtExpansion z) (V : ReferenceIsometry A B)
    (W : ReferenceIsometry C D) :
    let ω := liftState (V.prod W) z.state
    supp ω.marginalA = imageSpace V (supp z.state.marginalA) ∧
    supp ω.marginalB = imageSpace W (supp z.state.marginalB) ∧
    ω.marginalA.matrix.rank = schmidtRank z.amp := by
  dsimp only
  rw [← liftKet_state,(s.lift V W).left,(s.lift V W).right,s.left,s.right,rank_left]
  exact ⟨range_comp V s.X,range_comp W s.Y,(s.lift V W).card.symm.trans s.card⟩

end SchmidtExpansion

end StrongAdditivity
