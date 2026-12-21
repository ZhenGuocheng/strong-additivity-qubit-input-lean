import StrongAdditivity.DirectedLink
import StrongAdditivity.PathAlgebra

/-! # Expressing a transported square root as a product times one reference weight -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o i k : I}

def RootPath (f : w.UnitTransport o i) : Prop :=
  ∃ M : SeqMat w.Sizes, w.Generated o M ∧
    w.scale.Near (seqConj (seqAdj f.V) (rootSeq (w.block i))) (M * rootSeq (w.block o))

theorem RootPath.start (w : u.Samples K C) (o : I) :
    RootPath (UnitTransport.refl w o) := by
  refine ⟨1,.one,?_⟩
  rw [show seqAdj (UnitTransport.refl w o).V = 1 from
    funext fun j => Matrix.conjTranspose_one,seqConj_one,one_mul]

theorem RootPath.step {f : w.UnitTransport o i} {g : w.UnitTransport i k}
    (hf : RootPath f) (hg : Directed g) : RootPath (g.comp f) := by
  obtain ⟨M,hm,he⟩ := hf
  obtain ⟨D,hd,hl,hs⟩ := hg
  let t := g.comp f
  have hv : UnitarySeq (seqAdj t.V) := t.unit.adj
  have hp : w.Paired o (seqConj (seqAdj t.V) D) := by
    rw [← t.symm_V]
    exact hd.transport _
  have hb := hl.conj hv
  refine ⟨_,(Generated.exp hp hb).mul hm,?_⟩
  have ht := hs.conj hv
  have hc : seqAdj t.V * g.V = seqAdj f.V := by
    rw [show t.V = g.V * f.V from rfl,seqAdj_mul,mul_assoc,g.unit.left,mul_one]
  rw [hv.conj_mul,seqConj_comp,hc,← hl.exp_conj hv] at ht
  rw [mul_assoc]
  exact ht.trans (he.left hb.exp)

def Reach (w : u.Samples K C) (o i : I) : Prop :=
  ∃ f : w.UnitTransport o i, RootPath f

variable [DecidableEq I] [DecidableEq E] [Nonempty I] (h : w.Hypotheses)
include h

theorem Reach.row (hi : w.Reach o i) (hk : u.row.mate i = k) : w.Reach o k := by
  obtain ⟨f,hf⟩ := hi
  exact ⟨_,hf.step (h.row_directed hk)⟩

theorem Reach.col (hi : w.Reach o i) (hk : u.col.mate i = k) : w.Reach o k := by
  obtain ⟨f,hf⟩ := hi
  exact ⟨_,hf.step (h.col_directed hk)⟩

theorem Hypotheses.reach (o i : I) : w.Reach o i := by
  have ho : w.Reach o o := ⟨_,RootPath.start w o⟩
  rcases h.orbit o with ⟨a,p⟩|⟨a,b,d,e,f,p⟩
  · have ha := ho.row h p.r₀
    rcases p.covers i with rfl|rfl <;> assumption
  · have ha := ho.row h p.r₀
    have hb := ha.col h p.c₁
    have hd := hb.row h p.r₂
    have he := hd.col h p.c₃
    have hf := he.row h p.r₄
    rcases p.covers i with rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

end StrongAdditivity.Regulation.Samples
