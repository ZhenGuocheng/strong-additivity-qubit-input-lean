import StrongAdditivity.CycleHypotheses
import StrongAdditivity.WeightedStep
import StrongAdditivity.PolarSequence

/-! # Exponential comparison in column coordinates -/

noncomputable section
namespace StrongAdditivity
open Matrix QIT

variable {A : ℕ → Type} [∀ j, Fintype (A j)] [∀ j, DecidableEq (A j)]

theorem polar_cancel (X : SeqMat A) :
    seqAdj (polarSeq X) * X = rootSeq (seqAdj X) := by
  have he := congrArg (seqAdj (polarSeq X) * ·) (polar_right_seq X)
  rwa [← mul_assoc,(polar_unit X).left,one_mul,eq_comm] at he

theorem remove_polar {s : DecayScale} {X M N : SeqMat A} (he : s.Near (X * M) (X * N)) :
    s.Near (rootSeq (seqAdj X) * M) (rootSeq (seqAdj X) * N) := by
  have hh := he.left ((polar_unit X).adj.poly s)
  rw [← mul_assoc,← mul_assoc,polar_cancel] at hh
  exact hh

theorem return_polar {s : DecayScale} {X M N : SeqMat A}
    (he : s.Near (rootSeq (seqAdj X) * M) (rootSeq (seqAdj X) * N)) :
    s.Near (X * M) (X * N) := by
  have hh := he.left ((polar_unit X).poly s)
  rw [← mul_assoc _ _ M,← mul_assoc _ _ N,polar_right_seq] at hh
  exact hh

theorem reverse_exp_comm {s : DecayScale} {X L R D : SeqMat A}
    (h : LogBound s L) (hr : s.Poly R) (hd : D = -L)
    (hm : s.Near (rootSeq (seqAdj X) * D) (D * rootSeq (seqAdj X)))
    (hl : s.Near (X * (D * R)) (X * (R * D))) :
    s.Near (X * (expStep L * R)) (X * (R * expStep L)) := by
  have ht := hm.neg
  have hw := hl.neg
  simp only [hd,mul_neg,neg_mul,neg_neg] at ht hw
  exact return_polar (h.comm_weighted hr ht (remove_polar hw))

namespace Regulation.Samples
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    [DecidableEq I] [DecidableEq E] [Nonempty I]
    {i k : I} {P : w.Family} (h : w.Hypotheses)

include h

theorem Hypotheses.col_rel (hk : u.col.mate i = k) :
    w.scale.Near (polarSeq (w.block k) * seqAdj (polarSeq (w.block i)) * w.block i)
      (w.block k * expStep (w.colDiff i)) := by
  subst k
  have he := (h.col_link i).step_adj.left ((polar_unit (w.block (u.col.mate i))).poly w.scale)
  rw [← mul_assoc _ (rootSeq (seqAdj (w.block (u.col.mate i)))),polar_right_seq] at he
  rw [mul_assoc,polar_cancel]
  exact he

theorem Compatible.exp_col (hp : w.Compatible P) (hk : u.col.mate i = k) :
    w.scale.Near (w.block k * (expStep (w.colDiff i) * (P k).R))
      (w.block k * ((P k).R * expStep (w.colDiff i))) := by
  obtain ⟨a,ha⟩ := h.data
  have he : w.colDiff k = -w.colDiff i := by
    rw [colDiff,colDiff,(u.col.mate_eq).mpr hk.symm,hk,neg_sub]
  exact reverse_exp_comm (h.col_link i).log_bound (P k).right he
    (h.col_link k).smooth (hp.col_log ha h.gap k)

end Regulation.Samples
end StrongAdditivity
