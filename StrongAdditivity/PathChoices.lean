import StrongAdditivity.RootPath
import StrongAdditivity.MatchingChoice

/-! # Consistent choices of row and column coordinates -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    [DecidableEq I] [DecidableEq E] [Nonempty I] {o i k : I} (h : w.Hypotheses)

def rightCoord (f : w.UnitTransport o i) : SeqMat w.Sizes :=
  seqAdj (polarSeq (w.block i)) * f.V

omit [DecidableEq I] [DecidableEq E] [Nonempty I] in
theorem rightCoord_unit (f : w.UnitTransport o i) : UnitarySeq (rightCoord f) :=
  (polar_unit _).adj.mul f.unit

include h

theorem rightCoord_step (f : w.UnitTransport o i) (hk : u.col.mate i = k) :
    rightCoord ((UnitTransport.col h hk).comp f) = rightCoord f := by
  have hv : (UnitTransport.col h hk).V =
      polarSeq (w.block k) * seqAdj (polarSeq (w.block i)) := w.colUnit_L _ _ hk
  rw [rightCoord,UnitTransport.comp_V,hv,mul_assoc,← mul_assoc,
    (polar_unit _).left,one_mul]
  rfl

theorem Hypotheses.row_paths (o : I) :
    ∃ P : ∀ i, w.UnitTransport o i, (∀ i, RootPath (P i)) ∧
      ∀ i, (P (u.row.mate i)).V = (P i).V := by
  choose f hf using h.reach o
  obtain ⟨a,_,ha,hs⟩ := u.row.representatives o
  have he (i : I) : ∃ g : w.UnitTransport o i, RootPath g ∧ g.V = (f (a i)).V := by
    rcases hs i with hi|hi
    · rw [hi]
      exact ⟨_,hf i,rfl⟩
    · rw [hi]
      refine ⟨_,(hf _).step (h.row_directed (u.row.flip i)),?_⟩
      exact one_mul _
  choose P hp heq using he
  exact ⟨P,hp,fun i => by rw [heq,heq,ha]⟩

theorem Hypotheses.col_paths (o : I) :
    ∃ Q : ∀ i, w.UnitTransport o i,
      ∀ i, rightCoord (Q (u.col.mate i)) = rightCoord (Q i) := by
  choose f _ using h.reach o
  obtain ⟨a,_,ha,hs⟩ := u.col.representatives o
  have he (i : I) : ∃ g : w.UnitTransport o i, rightCoord g = rightCoord (f (a i)) := by
    rcases hs i with hi|hi
    · rw [hi]
      exact ⟨_,rfl⟩
    · rw [hi]
      exact ⟨_,rightCoord_step h (f _) (u.col.flip i)⟩
  choose Q heq using he
  exact ⟨Q,fun i => by rw [heq,heq,ha]⟩

end StrongAdditivity.Regulation.Samples
