import StrongAdditivity.MatchingChoice
import StrongAdditivity.Compatible

/-! # Equivalent representatives with exact agreement on one side -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {P : w.Family}

theorem Compatible.select_row (hp : w.Compatible P) (o : I) :
    ∃ Q : w.Family, (∀ i, (Q i).Same (P i)) ∧
      (∀ i, (Q (u.row.mate i)).L = (Q i).L) ∧ (Q o).L = (P o).L := by
  obtain ⟨f,ho,hf,hp'⟩ := u.row.representatives o
  have he (i : I) : ∃ X : w.EndAt i, X.Same (P i) ∧ X.L = (P (f i)).L := by
    rcases hp' i with hi|hi
    · rw [hi]
      exact ⟨P i,.refl _,rfl⟩
    · rw [hi]
      refine ⟨(w.rowBridge _ _ (u.row.flip i)).push (P (u.row.mate i)),
        hp.row_push (u.row.flip i),?_⟩
      exact Bridge.push_L _ _ rfl
  choose Q hs heq using he
  exact ⟨Q,hs,fun i => by rw [heq,heq,hf],by rw [heq,ho]⟩

theorem Compatible.select_col (hp : w.Compatible P) (o : I) :
    ∃ Q : w.Family, (∀ i, (Q i).Same (P i)) ∧
      (∀ i, (Q (u.col.mate i)).R = (Q i).R) ∧ (Q o).R = (P o).R := by
  obtain ⟨f,ho,hf,hp'⟩ := u.col.representatives o
  have he (i : I) : ∃ X : w.EndAt i, X.Same (P i) ∧ X.R = (P (f i)).R := by
    rcases hp' i with hi|hi
    · rw [hi]
      exact ⟨P i,.refl _,rfl⟩
    · rw [hi]
      refine ⟨(w.colBridge _ _ (u.col.flip i)).push (P (u.col.mate i)),
        hp.col_push (u.col.flip i),?_⟩
      exact Bridge.push_R _ _ rfl
  choose Q hs heq using he
  exact ⟨Q,hs,fun i => by rw [heq,heq,hf],by rw [heq,ho]⟩

end StrongAdditivity.Regulation.Samples
