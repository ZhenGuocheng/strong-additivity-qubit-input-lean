import StrongAdditivity.HermitianParts
import StrongAdditivity.PathImage
import StrongAdditivity.RoundAll

/-! # Simultaneous approximation of all products in the common weight -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {o : I} {M : I → SeqMat w.Sizes}

theorem Generated.part {X : SeqMat w.Sizes} (hx : w.Generated o X) (c : ℂ) :
    w.Generated o (seqPart c X) :=
  .add (.smul c hx) (Generated.smul c hx).adj

theorem root_bound (w : u.Samples K C) (o : I) : w.scale.HSBound (rootSeq (w.block o)) := by
  have he (j) : HS (rootSeq (w.block o) j) = HS (w.block o j) := by
    simpa only [rootSeq,Matrix.one_mul] using leftRoot_hs (w.block o j) 1
  simpa only [DecayScale.HSBound,he] using w.block_hs o

variable [DecidableEq I] [DecidableEq E] [Nonempty I] (h : w.Hypotheses)
include h

theorem Hypotheses.product_diagonal (hm : ∀ i, w.Generated o (M i)) :
    ∃ Z : I → SeqMat w.Sizes, ∃ U : (j : ℕ) → BasisU (w.Sizes j),
      (∀ i, w.scale.Near (M i * rootSeq (w.block o)) (Z i)) ∧
      ∀ i j, ∃ z, inFrame (U j) (Z i j) = Matrix.diagonal z := by
  let c : Bool → ℂ := fun b => if b then -Complex.I else 1
  let T : I × Bool → SeqMat w.Sizes := fun p => seqPart (c p.2) (M p.1)
  have ht (p : I × Bool) : w.Generated o (T p) := (hm p.1).part _
  have hf : w.scale.AlmostFamily (rootSeq (w.block o)) T :=
    ⟨w.root_bound o,rootSeq_adj _,fun _ => seqPart_adj _ _,
      fun p => (ht p).controlled h,fun p q => (ht p).comm h (ht q)⟩
  obtain ⟨G,N,he,hg⟩ := hf.simultaneous
  choose U d hd using hg
  let Z : I → SeqMat w.Sizes := fun i => mergeParts (N (i,false) * G) (N (i,true) * G)
  refine ⟨Z,U,fun i => ?_,fun i j => ?_⟩
  · exact recover_near (he (i,false)) (he (i,true))
  · exact ⟨_,merge_diag (M := N (i,false) * G) (N := N (i,true) * G)
      U j (hd j (i,false)) (hd j (i,true))⟩

end StrongAdditivity.Regulation.Samples
