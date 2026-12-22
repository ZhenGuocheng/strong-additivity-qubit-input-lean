import StrongAdditivity.LoopTrace
import StrongAdditivity.FrequencyLoops
import StrongAdditivity.PathNorms

/-! # Small trace of a shifted commutator and the two relative moments -/

noncomputable section
namespace StrongAdditivity.Regulation.Samples
open QIT Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

open Frequency IntegralProbe Filter
variable {I B E : Type} [Fintype I] [Fintype B] [DecidableEq B] [Fintype E]
    {u : Regulation I} {K : I → Matrix B E ℂ} {C : CMatrix I} {w : u.Samples K C}
    {i k l : I} {τ σ : ℕ → ℝ} {P Q : SeqMat w.Sizes} {m : LinkKind} {a b c : ℝ}
variable [DecidableEq I] [Nonempty I] [DecidableEq E] {o : Ordering u}
variable {n : ℕ}

theorem FrequencyPath.trace_fast (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col)
    (hp : w.FrequencyPath i i n P) (ht : BoundedFreq τ) :
    w.scale.Fast (fun j => ‖loopTrace (w.block i j) (P j) (τ j)‖) := by
  have hh := hp.loopcomm h ha hm hc (hp.shifted_inverse ht)
  rw [DecayScale.Near,← sub_mul] at hh
  apply ((w.block_hs i).mul_fast hh).of_bound
  exact Eventually.of_forall fun j =>
    (abs_of_nonneg (norm_nonneg _)).trans_le (loop_trace_bound _ _ _)

omit [DecidableEq I] [Nonempty I] [DecidableEq E] in
theorem FrequencyPath.cross_term (hp : w.FrequencyPath i i n P) :
    w.scale.Moderate (fun j =>
      HS (relativeLink (w.block i j) (w.block i j) (P j) * leftRoot (w.block i j))) := by
  apply (hp.moderate.mul (w.block_hs i)).of_bound
  refine Eventually.of_forall fun j => ?_
  rw [abs_of_nonneg (HS_nonneg _),← hs_root (w.block i j)]
  exact HS_mul_left _ _

end StrongAdditivity.Regulation.Samples
