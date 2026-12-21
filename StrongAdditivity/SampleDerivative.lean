import StrongAdditivity.WireDerivative
import StrongAdditivity.WireContinuity
import StrongAdditivity.FamilyLinks

/-! # The logarithmic derivative on the blocks of a sample -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open Matrix QIT

variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k : I}

def frame (w : u.Samples K C) (i : I) (j : ℕ) : SquareFrame (w.block i j) :=
  SquareFrame.ofUnit (w.block_unit i j)

def derive (w : u.Samples K C) (P : w.Family) : w.Family :=
  fun i => (P i).truncate (w.frame i) (w.frame i)

theorem derived (P : w.Family) (i : I) : (P i).Derivative (w.derive P i) :=
  (P i).derivative_truncate _ _ (w.block_hs i) (w.block_hs i)

theorem derived_left (P : w.Family) {Q : w.EndAt i} (h : (P i).Same Q) :
    w.scale.Near ((w.derive P i).L * w.block i)
      ((w.rowLog i * Q.L - Q.L * w.rowLog i) * w.block i) := by
  have hl : w.scale.Near (omegaSeq (w.block i) (w.block i) ((P i).L * w.block i))
      (omegaSeq (w.block i) (w.block i) (Q.L * w.block i)) := h.log (w.block_hs i)
  have he := DecayScale.Near.trans (derived P i) hl
  rw [omegaSeq_left] at he
  exact he

theorem derived_right (P : w.Family) {Q : w.EndAt i} (h : (P i).Same Q) :
    w.scale.Near (w.block i * (w.derive P i).R)
      (w.block i * (w.colLog i * Q.R - Q.R * w.colLog i)) := by
  have hl : w.scale.Near (omegaSeq (w.block i) (w.block i) ((P i).L * w.block i))
      (omegaSeq (w.block i) (w.block i) (Q.L * w.block i)) := h.log (w.block_hs i)
  have he := DecayScale.Near.trans (derived P i) hl
  rw [(w.derive P i).map,Q.map,omegaSeq_right] at he
  exact he

end StrongAdditivity.Regulation.Samples
