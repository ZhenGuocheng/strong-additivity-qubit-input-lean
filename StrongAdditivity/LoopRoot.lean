import StrongAdditivity.LoopCurvature
import StrongAdditivity.LoopBounds

/-! # Square root commutation for any bounded frequency path returning to its source -/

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

omit [DecidableEq I] [Nonempty I] [DecidableEq E] in
theorem FrequencyPath.curvature (hp : w.FrequencyPath i i n P) :
    w.scale.Moderate (fun j => curvatureCost (w.block i j) (P j)) :=
  (hp.cross_term.pow 2).add (hp.reverse.cross_term.pow 2)

theorem FrequencyPath.commroot (h : CycleData u K C a) (ha : a ≤ 1/2)
    (hm : Maximizing w o c) (hc : SingleCycle u.row u.col)
    (hp : w.FrequencyPath i i n P) :
    w.scale.Near (rootSeq (w.block i) * P) (P * rootSeq (w.block i)) := by
  apply DecayScale.Fast.of_sq
  apply fast_arbitrary hp.curvature
  intro k
  have ht : BoundedFreq (fun j => w.scale.x j ^ k) := by
    refine ⟨1,fun j => ?_⟩
    rw [abs_of_pos (pow_pos (w.scale.pos j) k)]
    exact pow_le_one₀ (w.scale.pos j).le (w.scale.small j)
  have hf := (hp.trace_fast h ha hm hc ht).add (hp.trace_fast h ha hm hc BoundedFreq.zero)
  have hv := (DecayScale.Moderate.inv_scale w.scale).pow k
  simp only [inv_pow] at hv
  refine ⟨_,hf.mul_mod hv,Eventually.of_forall fun j => ?_⟩
  rw [abs_of_nonneg (sq_nonneg _)]
  exact commroot_step (w.block_unit i j) (P j) (pow_pos (w.scale.pos j) k)

end StrongAdditivity.Regulation.Samples
