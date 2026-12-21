import StrongAdditivity.PairedLinks

/-! # One directed step for either type of link in left coordinates -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

theorem polar_conj (X : SeqMat A) :
    seqConj (seqAdj (polarSeq X)) (rootSeq X) = rootSeq (seqAdj X) := by
  rw [seqConj,seqAdj_adj,mul_assoc,polar_left,polar_cancel]

theorem polar_conj_back (X : SeqMat A) :
    seqConj (polarSeq X) (rootSeq (seqAdj X)) = rootSeq X := by
  rw [← polar_conj X,seqConj_comp,(polar_unit X).right,seqConj_one]

namespace Regulation.Samples
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o i k : I}

def Directed (f : w.UnitTransport i k) : Prop :=
  ∃ D : SeqMat w.Sizes, w.Paired k D ∧ LogBound w.scale D ∧
    w.scale.Near (rootSeq (w.block k)) (expStep D * seqConj f.V (rootSeq (w.block i)))

variable [Nonempty I] [DecidableEq I] [DecidableEq E] (h : w.Hypotheses)
include h

theorem Hypotheses.row_directed (hk : u.row.mate i = k) :
    Directed (UnitTransport.row w hk) := by
  refine ⟨_,h.row_pair k,(h.row_link k).log_bound,?_⟩
  have he := (h.row_link k).step
  rw [(u.row.mate_eq).mpr hk.symm] at he
  rw [show (UnitTransport.row w hk).V = 1 from rfl,seqConj_one]
  exact he

theorem Hypotheses.col_directed (hk : u.col.mate i = k) :
    Directed (UnitTransport.col h hk) := by
  refine ⟨_,h.col_pair k,h.col_bound k,?_⟩
  have hu := polar_unit (w.block k)
  have he := (h.col_link k).step.conj hu
  rw [polar_conj_back,hu.conj_mul,(u.col.mate_eq).mpr hk.symm] at he
  have hv : (UnitTransport.col h hk).V =
      polarSeq (w.block k) * seqAdj (polarSeq (w.block i)) := w.colUnit_L _ _ hk
  rw [hv,← seqConj_comp,polar_conj,colLeft,(h.col_link k).log_bound.exp_conj hu]
  exact he

end Regulation.Samples
end StrongAdditivity
