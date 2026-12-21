import StrongAdditivity.PathChoices

/-! # Common left weight after compatible row and column changes of basis -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o i : I}

theorem path_factor (f g : w.UnitTransport o i) :
    seqAdj f.V * w.block i * rightCoord g =
      seqConj (seqAdj f.V) (rootSeq (w.block i)) * (f.symm.comp g).V := by
  rw [rightCoord,UnitTransport.comp_V,f.symm_V,seqConj,seqAdj_adj]
  have hh : w.block i * seqAdj (polarSeq (w.block i)) = rootSeq (w.block i) := by
    calc
      _ = rootSeq (w.block i) * polarSeq (w.block i) * seqAdj (polarSeq (w.block i)) :=
        by rw [polar_left]
      _ = _ := by rw [mul_assoc,(polar_unit _).right,mul_one]
  simp only [mul_assoc]
  rw [← mul_assoc (w.block i) (seqAdj _),hh,← mul_assoc f.V (seqAdj _),f.unit.right,one_mul]

variable [DecidableEq I] [DecidableEq E] [Nonempty I] (h : w.Hypotheses)
include h

theorem RootPath.image {f : w.UnitTransport o i} (hf : RootPath f)
    (g : w.UnitTransport o i) :
    ∃ M : SeqMat w.Sizes, w.Generated o M ∧
      w.scale.Near (seqAdj f.V * w.block i * rightCoord g) (M * rootSeq (w.block o)) := by
  obtain ⟨M,hm,he⟩ := hf
  have hp := (f.symm.comp g).paired
  refine ⟨_,hm.mul (.pair hp),?_⟩
  rw [path_factor]
  refine (he.right hp.poly).trans ?_
  rw [mul_assoc,mul_assoc]
  exact (hp.root h).left (hm.controlled h).poly

theorem Hypotheses.path_image (o : I) :
    ∃ L R M : I → SeqMat w.Sizes,
      (∀ i, UnitarySeq (L i)) ∧ (∀ i, UnitarySeq (R i)) ∧
      (∀ i, L (u.row.mate i) = L i) ∧ (∀ i, R (u.col.mate i) = R i) ∧
      (∀ i, w.Generated o (M i)) ∧
      ∀ i, w.scale.Near (seqAdj (L i) * w.block i * R i) (M i * rootSeq (w.block o)) := by
  obtain ⟨P,hp,hr⟩ := h.row_paths o
  obtain ⟨Q,hc⟩ := h.col_paths o
  choose M hm he using fun i => (hp i).image h (Q i)
  exact ⟨fun i => (P i).V,fun i => rightCoord (Q i),M,
    fun i => (P i).unit,fun i => rightCoord_unit (Q i),hr,hc,hm,he⟩

end StrongAdditivity.Regulation.Samples
