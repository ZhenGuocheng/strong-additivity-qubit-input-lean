import StrongAdditivity.WeightedProducts
import StrongAdditivity.CycleHypotheses

/-! # Central representatives of a matrix and its adjoint -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i : I} {M N : SeqMat w.Sizes}

structure Paired (w : u.Samples K C) (i : I) (M : SeqMat w.Sizes) : Prop where
  poly : w.scale.Poly M
  rep : ∃ P Q : w.EndAt i, w.Central i P ∧ w.Central i Q ∧ Q.L = seqAdj P.L ∧
    w.scale.Near (P.L * w.block i) (M * w.block i) ∧
    w.scale.Near (Q.L * w.block i) (seqAdj M * w.block i)

namespace Paired

theorem adj (hm : w.Paired i M) : w.Paired i (seqAdj M) := by
  obtain ⟨P,Q,hp,hq,he,hl,hr⟩ := hm.rep
  exact ⟨hm.poly.adj,Q,P,hq,hp,by rw [he,seqAdj_adj],hr,by rwa [seqAdj_adj]⟩

variable [Nonempty I] [DecidableEq I] [DecidableEq E]

theorem root (hm : w.Paired i M) (h : w.Hypotheses) :
    w.scale.Near (rootSeq (w.block i) * M) (M * rootSeq (w.block i)) := by
  obtain ⟨P,Q,hp,hq,he,hl,hr⟩ := hm.rep
  obtain ⟨a,ha⟩ := h.data
  rw [he] at hr
  exact adjoint_factor hl hr (hp.root_left hq ha h.gap h.orbit he)

theorem comm (hm : w.Paired i M) (hn : w.Paired i N) (h : w.Hypotheses) :
    w.scale.Near (M * N * rootSeq (w.block i)) (N * M * rootSeq (w.block i)) := by
  obtain ⟨P,_,hp,_,_,hl,_⟩ := hm.rep
  obtain ⟨Q,_,hq,_,_,hr,_⟩ := hn.rep
  have he := near_root_iff.mpr ((Wire.mutual_replace hl).mp
    (hp.mutual hq (w.single h.orbit i)))
  have ht := near_root_iff.mpr hr
  refine DecayScale.Near.trans ?_ (he.trans (weighted_factor Q.left hn.poly hm.poly (hm.root h) ht))
  rw [mul_assoc,mul_assoc]
  exact ht.symm.left hm.poly

end Paired
end StrongAdditivity.Regulation.Samples
