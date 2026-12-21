import StrongAdditivity.UnitTransport
import StrongAdditivity.PairedAction
import StrongAdditivity.SequenceConjugation

/-! # Transporting a pair and recovering the action around the cycle -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k : I} {M : SeqMat w.Sizes}

theorem Central.of_same {P Q : w.EndAt i} (hp : w.Central i P)
    (he : Q.Same P) : w.Central i Q :=
  fun T ht => ((hp T ht).symm.replace he.symm).symm

theorem Paired.transport (hm : w.Paired i M) (f : w.UnitTransport i k) :
    w.Paired k (seqConj f.V M) := by
  obtain ⟨P,Q,hp,hq,he,hl,hr⟩ := hm.rep
  have hv := f.unit.poly w.scale
  exact ⟨(hv.mul hm.poly).mul hv.adj,f.base.push P,f.base.push Q,
    f.central hp,f.central hq,f.base.push_adj f.unit he,f.base.push_left_near f.unit hl,
    by rw [seqConj_adj]; exact f.base.push_left_near f.unit hr⟩

theorem UnitTransport.paired (f : w.UnitTransport i i) :
    w.Paired i f.V := by
  refine ⟨f.unit.poly _,f.base.toWire,f.symm.base.toWire,f.loop,f.symm.loop,f.symm_V,
    .refl _ _,?_⟩
  change w.scale.Near (f.symm.V * _) _
  rw [f.symm_V]

end StrongAdditivity.Regulation.Samples
