import StrongAdditivity.RowSupport
import StrongAdditivity.ScalarCycles

/-! # The two families of supported regular coefficients -/

noncomputable section
namespace StrongAdditivity
open QIT Matrix
open scoped Kronecker

variable {I B E : Type} [Fintype I] [DecidableEq I] [Fintype B] [DecidableEq B]
    [Fintype E] [DecidableEq E] {a : ℝ} {u : Regulation I} {K : I → Matrix B E ℂ}
    {C : CMatrix I}

structure CycleData (u : Regulation I) (K : I → Matrix B E ℂ) (C : CMatrix I) (a : ℝ) : Prop where
  regular : RegularCoefficients K a
  small : a ≤ 1
  row : RowSupport u.row K
  col : RowSupport u.col (adjBlocks K)
  linked : LinkedCost u.row u.col C
  herm : C.IsHermitian

theorem pair_data (V : ReferenceIsometry (Fin 2) (B × E)) {C : CMatrix (Fin 2)}
    (hc : C.IsHermitian) (ha : 0 < a) (ha' : a ≤ 1) {t : ℝ} (ht : 0 < t) :
    CycleData ((cycleReg twoMatch twoMatch).tune t ht) (flagged a (columns V)) C a := by
  refine ⟨(columns_orthogonal V).regular_flag ha ha',ha',RowSupport.pair _ _,
    RowSupport.pair _ _,?_,hc⟩
  intro i j _
  change (i = j ∨ twoMatch.mate i = j) ∧ (i = j ∨ twoMatch.mate i = j)
  fin_cases i <;> fin_cases j <;> decide

theorem six_support {i : Slot} {x y : Tri} (h : columns sixIso i x y ≠ 0) :
    (x,y) = position i := by
  by_contra he
  exact h (by simp [columns,six_entry,he])

theorem six_data (d : Slot → ℝ) (ha : 0 < a) (ha' : a ≤ 1) {t : ℝ} (ht : 0 < t) :
    CycleData ((cycleReg sixRow sixCol).tune t ht) (flagged a (columns sixIso)) (diagC d) a := by
  have he : adjBlocks (flagged a (columns sixIso)) = flagged a (adjBlocks (columns sixIso)) := by
    funext i
    rw [adjBlocks,flagged,Matrix.conjTranspose_kronecker,flag_self]
    rfl
  refine ⟨(columns_orthogonal sixIso).regular_flag ha ha',ha',?_,?_,?_,diagC_herm d⟩
  · apply RowSupport.flag
    intro i j b e f hi hj
    apply (sixRow_eq i j).mp
    rw [← six_support hi,← six_support hj]
  · rw [he]
    apply RowSupport.flag
    intro i j b e f hi hj
    have h (k : Slot) (a : Tri) (hh : adjBlocks (columns sixIso) k b a ≠ 0) :
        (a,b) = position k := six_support (fun hn => hh (by simp [adjBlocks,hn]))
    apply (sixCol_eq i j).mp
    rw [← h i e hi,← h j f hj]
  · intro i j hij
    have he' : i = j := by
      by_contra hn
      exact hij (by simp [diagC,hn])
    exact ⟨Or.inl he',Or.inl he'⟩

end StrongAdditivity
