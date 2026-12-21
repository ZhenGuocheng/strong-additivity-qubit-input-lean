import StrongAdditivity.TransportRules

/-! # Extending a commuting action by two uses of the single cycle -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : I}

def Central (w : u.Samples K C) (o : I) (N : w.EndAt o) : Prop :=
  ∀ P : w.Family, w.Compatible P → N.Mutual (P o)

theorem Central.extend {N : w.EndAt o} (hn : w.Central o N) (h : w.Single o) :
    ∃ P : w.Family, w.Compatible P ∧ P o = N := by
  obtain ⟨B,_,hb⟩ := h
  obtain ⟨Q,hq,he⟩ := hb B (.refl _)
  apply hb
  rw [← he]
  exact (hn Q hq).symm

theorem Central.mutual {N M : w.EndAt o} (hn : w.Central o N) (hm : w.Central o M)
    (h : w.Single o) : N.Mutual M := by
  obtain ⟨P,hp,he⟩ := hm.extend h
  rw [← he]
  exact hn P hp

end StrongAdditivity.Regulation.Samples
