import StrongAdditivity.LogBins
import StrongAdditivity.RelativeGap
import StrongAdditivity.LogRatioIdentities

/-! # The trace commutator and both weights on the remaining polar unitary -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable {v d e f g : I} {n : ℕ}
variable [DecidableEq I] [Nonempty I] [DecidableEq E] {o : Ordering u}

namespace TreeFrame
variable (T : w.TreeFrame v)

theorem tracecomm (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col) (e f : I) :
    w.scale.Fast (fun j => traceNorm (commMat (T.H e j) (T.H f j))) := by
  have hb : w.scale.Moderate (fun j => HS (T.H e j)) := by
    simp_rw [T.H_hs]
    exact w.block_hs e
  have hh := T.logbins h ha hm hc e f
  apply (((DecayScale.Moderate.const w.scale 2).mul hb).mul_fast hh.sqrt).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (traceNorm_nonneg _)]
  exact gap_trace (eig_pos (w.block_unit e j)) (T.root_diag e j) (T.H f j)

theorem weighted_logbins (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col) :
    w.scale.Fast (fun j => logEnergy (T.basis v j) (logs w v j) (T.U j * T.H v j)) ∧
    w.scale.Fast (fun j => logEnergy (T.basis v j) (logs w v j) (T.H v j * T.U j)) := by
  have he : w.scale.Fast (fun j => HS (commMat (T.H v j) (T.U j))) :=
    (T.globalcomm h ha hm hc v v BoundedFreq.zero).1
  have hh := (DecayScale.Moderate.const w.scale 32).mul_fast (he.mul he)
  constructor
  · apply hh.of_bound
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (logEnergy_nonneg _ _ _),← sq]
    exact (le_add_of_nonneg_right (logEnergy_nonneg _ _ _)).trans
      (logEnergy_pair (eig_pos (w.block_unit v j)) (T.root_diag v j) (T.U j))
  · apply hh.of_bound
    refine Eventually.of_forall fun j => ?_
    rw [abs_of_nonneg (logEnergy_nonneg _ _ _),← sq]
    exact (le_add_of_nonneg_left (logEnergy_nonneg _ _ _)).trans
      (logEnergy_pair (eig_pos (w.block_unit v j)) (T.root_diag v j) (T.U j))

end TreeFrame

end StrongAdditivity.Regulation.Samples
