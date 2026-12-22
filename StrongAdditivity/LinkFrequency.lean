import StrongAdditivity.FrequencyCoordinates
import StrongAdditivity.FrequencyPolar
import StrongAdditivity.LinkActions

/-! # Transport of compatible actions at bounded variable frequencies -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    [DecidableEq I] [DecidableEq E] [Nonempty I] {i k : I} {P : w.Family}
    {τ : ℕ → ℝ} {b : ℝ}

variable (h : w.Hypotheses)
include h

theorem Hypotheses.row_back (hk : u.row.mate i = k) :
    LogLink w.scale (w.block k) (w.block i) (-w.rowDiff i) := by
  have he : w.rowDiff k = -w.rowDiff i := by
    rw [rowDiff,rowDiff,(u.row.mate_eq).mpr hk.symm,hk,neg_sub]
  have hh := h.row_link k
  rwa [(u.row.mate_eq).mpr hk.symm,he] at hh

theorem Hypotheses.col_back (hk : u.col.mate i = k) :
    LogLink w.scale (seqAdj (w.block k)) (seqAdj (w.block i)) (-w.colDiff i) := by
  have he : w.colDiff k = -w.colDiff i := by
    rw [colDiff,colDiff,(u.col.mate_eq).mpr hk.symm,hk,neg_sub]
  have hh := h.col_link k
  rwa [(u.col.mate_eq).mpr hk.symm,he] at hh

variable (hp : w.Compatible P)
include hp

theorem Compatible.row_frequency (hk : u.row.mate i = k) (ht : ∀ j, |τ j| ≤ b) :
    let T := relative (w.block k) (w.block i) τ
    w.scale.Near (T * (P i).L * rootSeq (w.block i)) ((P k).L * T * rootSeq (w.block i)) := by
  obtain ⟨a,ha⟩ := h.data
  subst k
  have hu := (polar_unit (w.block i)).poly w.scale
  exact link_transport (h.row_link i) (h.row_back rfl) ht (P i).left (P _).left
    ((hu.mul (P i).right).mul hu.adj) (left_action (P i)) (near_root_iff.mpr (hp.row i))
    (near_root_iff.mpr (hp.row_log ha h.gap i))

theorem Compatible.col_frequency (hk : u.col.mate i = k) (ht : ∀ j, |τ j| ≤ b) :
    let T := powers (w.block k) τ * (polarSeq (w.block k) * seqAdj (polarSeq (w.block i))) *
      powers (w.block i) (-τ)
    w.scale.Near (T * (P i).L * rootSeq (w.block i)) ((P k).L * T * rootSeq (w.block i)) := by
  obtain ⟨a,ha⟩ := h.data
  dsimp only
  rw [Frequency.col_change,near_root_iff,← coord_iff]
  have he := hp.unit_col h hk
  rw [Bridge.push_iff,Wire.Same] at he
  change w.scale.Near ((w.colUnit i k hk).toWire.L * (P i).L * w.block i)
    ((P k).L * (w.colUnit i k hk).toWire.L * w.block i) at he
  rw [colUnit_L] at he
  have hd : w.scale.Near (rightAct (w.block i) (P i).L * rootSeq (seqAdj (w.block i)))
      (rightAct (w.block k) (P k).L * rootSeq (seqAdj (w.block i))) := by
    have hm := (coord_iff (s := w.scale) (X := w.block i) (Y := w.block k)
      (M := (P i).L) (N := (P k).L) 1)
    simpa only [mul_one,one_mul] using (hm.mpr (by simpa only [mul_one] using he))
  subst k
  exact link_transport (h.col_link i) (h.col_back rfl) ht (right_poly _ (P i).left)
    (right_poly _ (P _).left) (P i).right (right_action (P i)) hd
    (move_comm (right_poly _ (P i).left) (P i).right (right_action (P i))
      (h.col_link i).smooth (remove_polar (hp.col_log ha h.gap i)))

end StrongAdditivity.Regulation.Samples
