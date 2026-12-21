import StrongAdditivity.RootSequence
import StrongAdditivity.WeightedCommutation
import StrongAdditivity.DerivedFamily
import StrongAdditivity.SingleCycle

/-! # Central actions and the two square roots at their base vertex -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

theorem gradSeq_adj (X M : SeqMat A) :
    seqAdj (seqLogR X * M - M * seqLogR X) = -gradSeq (seqAdj X) (seqAdj M) := by
  funext j
  have he : logLeft (seqAdj X j) = logRight (X j) := by
    rw [seqAdj,logLeft,logRight,Matrix.conjTranspose_conjTranspose]
  simp only [seqAdj,Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,seqLogR,
    Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,(logRight_herm _).eq]
  rw [gradSeq,commMat,he,neg_sub]
  rfl

namespace Regulation.Samples
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    [Nonempty I] [DecidableEq I] [DecidableEq E] {a : ℝ} {i : I} {P Q : w.EndAt i}
    (hp : w.Central i P) (hq : w.Central i Q)
    (h : CycleData u K C a) (hu : u.Separated) (hc : SingleCycle u.row u.col)
include hp hq h hu hc

theorem Central.root_left (he : Q.L = seqAdj P.L) :
    w.scale.Near (rootSeq (w.block i) * P.L) (P.L * rootSeq (w.block i)) := by
  obtain ⟨T,ht,ht'⟩ := hp.extend (w.single hc i)
  have hm := (hq _ (ht.derivative h hu)).symm
  have hd := (derived T i).left
  rw [ht'] at hd
  have hb := (Wire.mutual_replace hd).mp hm
  rw [he] at hb
  exact root_seq (w.block_unit i) (w.block_hs i) hb

theorem Central.root_right (he : Q.R = seqAdj P.R) :
    w.scale.Near (rootSeq (seqAdj (w.block i)) * seqAdj P.R)
      (seqAdj P.R * rootSeq (seqAdj (w.block i))) := by
  obtain ⟨T,ht,ht'⟩ := hp.extend (w.single hc i)
  have hm := (hq _ (ht.derivative h hu)).symm
  have hd := (derived T i).right
  rw [ht'] at hd
  have hb := ((Wire.mutual_replace_right hd).mp hm).adj.symm.neg
  rw [he,seqAdj_mul,seqAdj_mul,seqAdj_mul,seqAdj_mul,gradSeq_adj,seqAdj_adj] at hb
  simp only [mul_neg,neg_mul,neg_neg] at hb
  apply root_seq (seqAdj_unit (w.block_unit i)) (adj_moderate (w.block_hs i))
  rw [seqAdj_adj]
  exact hb

end Regulation.Samples
end StrongAdditivity
